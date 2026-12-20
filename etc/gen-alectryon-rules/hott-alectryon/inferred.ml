(* Read the state immediately after the sentence, not the final state of
   the proof. Never rerun elaboration, tactics or typeclass search. *)
open Fleche
open Names

(* Avoid expanding arbitrarily large shared terms into a static page. *)
let check_size sigma term =
  let budget = ref 2048 in
  let rec visit t =
    decr budget;
    if !budget < 0 then raise Not_found;
    EConstr.iter sigma visit t
  in
  visit term

let describe env sigma ~expected typ body =
  let print value term =
    check_size sigma term;
    let flags = PrintingFlags.current () in
    let flags = if not value then flags else
      { flags with extern = { flags.extern with implicits = true;
                              implicits_explicit_args = true; notations = false;
                              projections = false; coercions = true } }
    in
    (* Externalization can expand a compact term into a huge printable
       tree. Bound this separately from the kernel traversal above. *)
    let pp = Goal_links.tagged ~limit:2048 ~value ~flags env sigma term in
    let text, links = Goal_links.render pp in
    if String.length text > 65536 then raise Not_found;
    `List [`String text; links]
  in
  let typ_text = print false typ in
  let body = match body with
    | None -> `Null
    | Some term -> print true term
  in
  `Assoc ["type", typ_text; "expected", `Bool expected; "term", body;
          "class", `Bool (Typeclasses.is_class_type env sigma typ)]

(* In proofs, Rocq retains evar locations even for many solved evars.
   A solved evar no longer has its expected type. Report the type of its
   actual solution instead. Do not call a partial solution a closed term. *)
let proof sigma add =
  let collect _ (Evd.EvarInfo info) () =
    let loc, kind = Evd.evar_source info in
    match kind with
    | QuestionMark { qm_record_field = None; _ } | ImplicitArg _ ->
      add loc (fun () ->
        let env = Evd.evar_filtered_env (Global.env ()) info in
        let data = match Evd.evar_body info with
          | Evd.Evar_empty -> describe env sigma ~expected:true (Evd.evar_concl info) None
          | Evd.Evar_defined term ->
            check_size sigma term;
            let typ = Retyping.get_type_of env sigma term in
            let body = if Evarutil.has_undefined_evars sigma term then None else Some term in
            describe env sigma ~expected:(EConstr.isEvar sigma term) typ body
        in
        match kind with
        | ImplicitArg (r, (index, id), _) ->
          let file, name = Goal_links.destination r in
          `List [`String file; `String name; `Int index; `String (Id.to_string id)], data
        | _ -> `Null, data)
    | _ -> ()
  in
  Evd.fold collect sigma ()

(* A direct Definition has no proof state. For a whole-body hole the
   checked transparent constant is the solution, before section discharge.
   Peel only ordinary binders, checking their correspondence individually. *)
let definition id binders =
  let env = Global.env () in
  let c = Constant.make2 (Lib.current_mp ()) id in
  let cb = Environ.lookup_constant c env in
  let body = match cb.const_body with Def t -> t | _ -> raise Not_found in
  let peel (env, body, typ) name =
    match Constr.kind body, Constr.kind typ with
    | Lambda (na, ty, rest), Prod (na', _, tail)
      when Name.equal na.binder_name name.CAst.v && Name.equal na'.binder_name name.v ->
      Environ.push_rel (LocalAssum (na, ty)) env, rest, tail
    | _ -> raise Not_found
  in
  let env, body, typ = List.fold_left (fun acc -> function
    | Constrexpr.CLocalAssum (names, _, Default _, _) -> List.fold_left peel acc names
    | _ -> raise Not_found) (env, body, cb.const_type) binders in
  let sigma = Evd.from_env env in
  env, sigma, body, typ

(* In a direct application the checked arguments also identify positional
   holes, provided the head survived elaboration and no arguments were
   inserted or reordered. Use its instantiated product, not the inferred
   type of the solution: the two need not be syntactically identical. *)
let direct add id binders (expr : Constrexpr.constr_expr) =
  let open Constrexpr in
  let application q args =
    List.iteri (fun i arg -> match arg.CAst.v with
      | CHole None -> add arg.loc (fun () ->
          let env, sigma, body, _ = definition id binders in
          let head, actual = Constr.decompose_app body in
          if not (Constr.isRef head && Array.length actual = List.length args &&
                  GlobRef.UserOrd.equal (fst (Constr.destRef head)) (Nametab.locate q))
          then raise Not_found;
          let typ = Retyping.get_type_of env sigma (EConstr.of_constr head) in
          let preceding = Array.map EConstr.of_constr (Array.sub actual 0 i) in
          let typ = Reductionops.hnf_prod_appvect env sigma typ preceding in
          match EConstr.kind sigma (Reductionops.whd_all env sigma typ) with
          | Prod (_, domain, _) ->
            `Null, describe env sigma ~expected:true domain (Some (EConstr.of_constr actual.(i)))
          | _ -> raise Not_found)
      | _ -> ()) args
  in
  match expr.v with
  | CHole None -> add expr.loc (fun () ->
      let env, sigma, body, typ = definition id binders in
      `Null, describe env sigma ~expected:true (EConstr.of_constr typ) (Some (EConstr.of_constr body)))
  | CAppExpl ((q, _), args) -> application q args
  | CApp ({v = CRef (q, _); _}, args) when List.for_all (fun (_, arg) -> Option.is_empty arg) args ->
    application q (List.map fst args)
  | _ -> ()

let extract ~token source (node : Doc.Node.t) ast =
  let ast = Coq.Ast.to_coq ast in
  let entries = ref [] in
  let add loc make = match loc with
    | None -> ()
    | Some loc ->
      let start, stop = Loc.unloc loc in
      if Option.map (fun command -> command.Loc.fname) ast.loc = Some loc.fname &&
         node.range.start.offset <= start && start < stop && stop <= node.range.end_.offset then
        match Coq.Protect.eval ~token ~f:make () with
        | { r = Completed (Ok (arg, data)); _ } ->
          if arg <> `Null || (stop = start + 1 && source.[start] = '_') then
            entries := `List [`Int start; `Int stop; arg; data] :: !entries
        | { r = Completed (Error _); _ } -> ()
        | { r = Interrupted; _ } -> failwith "Inference printing interrupted"
  in
  let open Vernacexpr in
  let run () =
    (match ast.v with
     | { control = []; expr = VernacSynPure (VernacDefinition ((NoDischarge, _),
         ({v = Name id; _}, _), DefineBody (binders, None, expr, Some _))); _ }
     | { control = []; expr = VernacSynPure (VernacInstance (({v = Name id; _}, _),
         binders, _, Some (false, expr), _)); _ } -> direct add id binders expr
     | _ -> ());
    Option.iter (fun lemmas ->
        let top = Vernacstate.LemmaStack.get_top (Coq.State.Proof.to_coq lemmas) in
        proof (Proof.data (Declare.Proof.get top)).sigma add)
      (Coq.State.lemmas ~st:node.state);
    (* Restriction can create several evars for the same source hole. *)
    List.sort_uniq Stdlib.compare !entries
  in
  match Coq.State.in_state ~token ~st:node.state ~f:run () with
  | { r = Completed (Ok entries); _ } -> entries
  | { r = Completed (Error _); _ } -> []
  | { r = Interrupted; _ } -> failwith "Inference extraction interrupted"
