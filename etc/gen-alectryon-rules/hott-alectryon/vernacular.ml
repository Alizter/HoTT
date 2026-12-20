(* Additional source events not provided by Dumpglob. Read only Flèche's
   checked ASTs and name tables. Do not replay commands or tactics. *)
open Fleche
open Names
open Ltac_plugin
open Ltac2_plugin
open Vernacexpr

let path mp =
  let file, modules = Lib.split_modpath mp in
  let path = if modules = [] then "<>" else DirPath.to_string (DirPath.make modules) in
  DirPath.to_string file, path

let argument witness args =
  let wit = Genarg.rawwit witness in
  Genarg.out_gen wit (List.find (fun arg -> Genarg.has_type arg wit) args)

(* Global Ltac2 bodies have lost their locations. Use the checked command's
   name table and Ltac2's own binder and variable lookup on the parsed body. *)
let rec ltac2 reference bound (t : Tac2expr.raw_tacexpr) =
  let open Tac2expr in
  let visit = ltac2 reference in
  let bind = Tac2print.ids_of_pattern in
  match t.v with
  | CTacRef (RelId q as r) ->
    (match Tac2typing_env.get_variable0 (fun id -> Id.Set.mem id bound) r with
     | ArgArg (TacConstant key) when not (Tac2env.interp_global key).gdata_mutable ->
       reference q key
     | _ -> ())
  | CTacApp (f, args) -> visit bound f; List.iter (visit bound) args
  | CTacFun (args, body) -> visit (List.fold_left bind bound args) body
  | CTacLet (recursive, defs, body) ->
    let inner = List.fold_left (fun ids (p, _) -> bind ids p) bound defs in
    List.iter (fun (_, e) -> visit (if recursive then inner else bound) e) defs;
    visit inner body
  | CTacCse (e, cases) ->
    visit bound e;
    List.iter (fun (p, e) -> visit (bind bound p) e) cases
  | CTacCnv (e, _) -> visit bound e
  | _ -> ()

let node source (node : Doc.Node.t) expr =
  let first = node.range.start.offset and last = node.range.end_.offset in
  let text = String.sub source first (last - first) in
  let events = ref [] in
  let emit start token kind file path name =
    let stop = start + String.length token in
    if first <= start && start < stop && stop <= last &&
       String.sub source start (stop - start) = token then
      events := `List [`Int start; `Int stop; `String kind; file; `String path; `String name] :: !events
  in
  let exact loc token kind file path name = match loc with
    | Some loc when loc.Loc.ep - loc.bp = String.length token ->
      emit loc.bp token kind file path name
    | _ -> ()
  in
  let scope token file name =
    (* Scope names are plain strings in the AST, without their own Loc.t.
       Accept only an exact final argument, immediately before the dot. *)
    if String.ends_with ~suffix:(" " ^ token ^ ".") text then
      emit (last - 1 - String.length token) token "scope" file "<>" name
  in
  let rec delimiters () () (expr : Constrexpr.constr_expr) =
    (match expr.v, expr.loc with
     | CDelimiters (_, token, _), Some loc ->
       let start = loc.ep - String.length token in
       if first < start && loc.ep <= last && source.[start - 1] = '%' then
         emit start token "scope" (`String "") "<>" (Notation.find_delimiters_scope token)
     | _ -> ());
    Constrexpr_ops.fold_constr_expr_with_binders (fun _ () -> ()) delimiters () () expr
  in
  let terms binders body =
    if String.contains text '%' then
      delimiters () () (CAst.make (Constrexpr.CProdN (binders, body)))
  in
  let ltac2 = ltac2 (fun q key ->
    let file, path = path (KerName.modpath key) in
    exact q.loc (Libnames.string_of_qualid q) "ltac2" (`String file) path
      (Id.to_string (KerName.label key))) in
  let rec visit (t : Tacexpr.raw_tactic_expr) =
    let open Tacexpr in
    match t.v with
    | TacArg (TacGeneric (_, arg)) ->
      let wit = Genarg.rawwit Ltac2_ltac1_plugin.Tac2core_ltac1.wit_ltac2in1 in
      if Genarg.has_type arg wit then
        let ids, body = Genarg.out_gen wit arg in
        ltac2 (Id.Set.of_list (List.map (fun id -> id.CAst.v) ids)) body
    | TacArg (TacCall {v = q, _; _}) ->
      let key = Tacenv.locate_tactic q in
      let entry = KerName.Map.find key (Tacenv.ltac_entries ()) in
      if not entry.tac_for_ml && entry.tac_redef = [] then
        let file, path = path (KerName.modpath key) in
        exact q.loc (Libnames.string_of_qualid q) "ltac" (`String file) path
          (Id.to_string (KerName.label key))
    | TacAlias (key, _) ->
      (* The parser selected this exact alias. Match its module and entire
         production, not just the initial word; ambiguous productions are
         rejected by the same unique-target check as term references. *)
      let file, path = path (KerName.modpath key) in
      let production = Pp.string_of_ppcmds (Pptactic.pr_alias_key key) in
      let token = List.hd (String.split_on_char ' ' production) in
      (match t.loc with
       | Some loc when loc.bp + String.length token <= loc.ep &&
                       not (String.starts_with ~prefix:"(" token) ->
         emit loc.bp token "tacnot" (`String file) path production
       | _ -> ())
    | TacThen (a,b) | TacOr (a,b) | TacOrelse (a,b) -> visit a; visit b
    | TacThens (a, bs) -> visit a; List.iter visit bs
    | TacFirst ts | TacSolve ts | TacDispatch ts -> List.iter visit ts
    | TacTry t | TacRepeat t | TacProgress t | TacSelect (_, t) -> visit t
    | _ -> () (* In particular do not cross Ltac binders. *)
  in
  (match expr with
   | VernacSynPure (VernacDeclareScope name) -> scope name `Null name
   | VernacSynPure (VernacOpenCloseScope (_, token)) ->
     (* Scope identity is a global string, not a qualified name. The
        renderer checks for a unique declaration in the loaded modules. *)
     scope token (`String "") (Notation.normalize_scope token)
   | VernacSynPure (VernacDefinition (_, _, ProveBody (binders, typ))) -> terms binders typ
   | VernacSynPure (VernacDefinition (_, _, DefineBody (binders, _, body, typ))) ->
     terms binders body; Option.iter (terms []) typ
   | VernacSynPure (VernacStartTheoremProof (_, proofs)) ->
     List.iter (fun (_, (binders, typ)) -> terms binders typ) proofs
   | VernacSynterp (VernacExtend ({ext_entry; _}, args)) ->
     let _, path = path (Lib.current_mp ()) in
     (match ext_entry with
      | "VernacDeclareTactic2Definition" ->
        (match argument G_ltac2.wit_ltac2_entry args with
         | StrVal (false, recursive, defs) ->
           (* In the post-command state the new names are visible. Only a
              recursive body can refer to them; skip shadowed imports. *)
           let bound = List.fold_left (fun ids (id, _) -> match id.CAst.v with
             | Name id' ->
               let name = Id.to_string id' in
               exact id.loc name "ltac2" `Null path name;
               if recursive then ids else Id.Set.add id' ids
             | Anonymous -> ids) Id.Set.empty defs in
           List.iter (fun (_, body) -> ltac2 bound body) defs
         | _ -> ())
      | "VernacLtac2" -> ltac2 Id.Set.empty (argument G_ltac2.wit_ltac2_expr args)
      | "VernacDeclareTacticDefinition" ->
        let declarations = argument (Genarg.wit_list G_ltac.wit_ltac_tacdef_body) args in
        List.iter (function
          | Tacexpr.TacticDefinition (id, body) ->
            let name = Id.to_string id.v in
            exact id.loc name "ltac" `Null path name;
            (match body.v with TacArg (TacGeneric _) -> visit body | _ -> ())
          | TacticRedefinition _ -> ()) declarations
      | "VernacTacticNotation" ->
        let items = argument (Genarg.wit_list G_ltac.wit_ltac_production_item) args in
        let item = function
          | Tacentries.TacTerm word -> word
          | TacNonTerm (_, ((category, _), _)) -> "(" ^ category ^ ")"
        in
        (match items with
         | TacTerm word :: _ ->
           let pos = String.index text '"' in
           if String.ends_with ~suffix:"Tactic Notation" (String.trim (String.sub text 0 pos)) &&
              String.get text (pos + 1 + String.length word) = '"' then
             emit (first + pos + 1) word "tacnot" `Null path (String.concat " " (List.map item items))
         | _ -> ())
      | "VernacSolve" | "VernacSolveParallel" -> visit (argument Tacarg.wit_tactic args)
      | _ -> ())
   | _ -> ());
  !events

let events ~token (doc : Doc.t) =
  List.concat_map (fun (n : Doc.Node.t) -> match n.ast with
    | None -> []
    | Some ast ->
      match (Coq.Ast.to_coq ast.v).v with
      | { control = []; expr = (VernacSynPure (VernacDeclareScope _ | VernacOpenCloseScope _
                                               | VernacDefinition _ | VernacStartTheoremProof _)
                               | VernacSynterp (VernacExtend _)) as expr; _ } ->
        let f = node doc.contents.raw n in
        (match Coq.State.in_state ~token ~st:n.state ~f expr with
         | { r = Completed (Ok events); _ } -> events
         | { r = Completed (Error _); _ } -> []
         | { r = Interrupted; _ } -> failwith "Vernacular linking interrupted")
      | _ -> []) doc.nodes
