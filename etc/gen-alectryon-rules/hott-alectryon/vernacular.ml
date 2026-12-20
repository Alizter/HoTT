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

let event start stop kind file path name =
  `List [`Int start; `Int stop; `String kind; file; `String path; `String name]

(* Command keywords have no individual locations. Check the exact spelling
   at the sentence boundary, never search past comments or arbitrary attributes.
   Keep spaces and the final dot outside the links so the sentence can be pinned. *)
let command source (node : Doc.Node.t) expr =
  let first = node.range.start.offset and last = node.range.end_.offset in
  let matches pos s =
    pos + String.length s <= last && String.sub source pos (String.length s) = s
  in
  let rec spaces pos =
    if pos < last && String.contains " \t\r\n" source.[pos] then spaces (pos + 1) else pos
  in
  let start =
    let attrs = ["#[export]"; "#[global]"; "#[local]"; "Local "; "Global "; "Private "] in
    match List.find_opt (matches first) attrs with
    | None -> first
    | Some attr -> spaces (first + String.length attr)
  in
  let link ?(pos=start) name =
    let rec words acc pos = function
      | [] -> List.rev acc
      | word :: rest ->
        let stop = pos + String.length word in
        if matches pos word && stop < last && String.contains " \t\r\n.\"(" source.[stop] then
          let item = event pos stop "vernac" (`String "Rocq") Coq_config.version name in
          words (item :: acc) (spaces stop) rest
        else []
    in
    words [] pos (String.split_on_char ' ' name)
  in
  let import = function Import -> "Import" | Export -> "Export" in
  match expr with
  | VernacSynPure (VernacProof (None, None)) -> link "Proof"
  | VernacSynPure (VernacProof (None, Some _)) -> link "Proof using"
  | VernacSynPure (VernacProof (Some _, None)) -> link "Proof with"
  | VernacSynPure (VernacEndProof (Proved (Opaque, None))) -> link "Qed"
  | VernacSynPure (VernacEndProof (Proved (Transparent, None))) -> link "Defined"
  | VernacSynPure VernacAbort -> link "Abort"
  | VernacSynPure (VernacDefinition (_, ({v = Anonymous; _}, _), _)) -> link "Goal"
  | VernacSynPure (VernacDefinition ((_, Decls.Definition), _, _)) -> link "Definition"
  | VernacSynPure (VernacDefinition ((_, Decls.Example), _, _)) -> link "Example"
  | VernacSynPure (VernacDefinition ((_, Decls.Let), _, _)) -> link "Let"
  | VernacSynPure (VernacStartTheoremProof (kind, _)) ->
    link (match kind with
      | Theorem -> "Theorem" | Lemma -> "Lemma" | Fact -> "Fact" | Remark -> "Remark"
      | Property -> "Property" | Proposition -> "Proposition" | Corollary -> "Corollary")
  | VernacSynPure (VernacInductive (kind, _)) ->
    link (match kind with
      | Inductive_kw -> "Inductive" | CoInductive -> "CoInductive" | Variant -> "Variant"
      | Record -> "Record" | Structure -> "Structure" | Class _ -> "Class")
  | VernacSynPure (VernacFixpoint _) -> link "Fixpoint"
  | VernacSynPure (VernacCoFixpoint _) -> link "CoFixpoint"
  | VernacSynPure (VernacInstance _) -> link "Instance"
  | VernacSynPure (VernacExistingInstance _) -> link "Existing Instance"
  | VernacSynPure (VernacExistingClass _) -> link "Existing Class"
  | VernacSynPure (VernacArguments _) -> link "Arguments"
  | VernacSynPure (VernacContext _) -> link "Context"
  | VernacSynPure (VernacAssumption ((discharge, kind), _, _)) ->
    let either singular plural = link (if matches start plural then plural else singular) in
    (match discharge, kind with
     | DoDischarge, Definitional -> either "Variable" "Variables"
     | DoDischarge, Logical -> either "Hypothesis" "Hypotheses"
     | NoDischarge, Definitional -> either "Parameter" "Parameters"
     | NoDischarge, Logical -> either "Axiom" "Axioms"
     | _ -> [])
  | VernacSynPure (VernacAbbreviation _) -> link "Abbreviation"
  | VernacSynPure (VernacDeclareScope _) -> link "Declare Scope"
  | VernacSynPure (VernacOpenCloseScope (opening, _)) -> link (if opening then "Open Scope" else "Close Scope")
  | VernacSynterp (VernacNotation (infix, _)) -> link (if infix then "Infix" else "Notation")
  | VernacSynterp (VernacReservedNotation (infix, _)) -> link (if infix then "Reserved Infix" else "Reserved Notation")
  | VernacSynterp (VernacBeginSection _) -> link "Section"
  | VernacSynterp (VernacDefineModule _) -> link "Module"
  | VernacSynterp (VernacDeclareModuleType _) -> link "Module Type"
  | VernacSynterp (VernacImport ((flag, _), _)) -> link (import flag)
  | VernacSynterp (VernacRequire (from, flag, _)) ->
    let name = match flag with None -> "Require" | Some (flag, _) -> "Require " ^ import flag in
    (match from with
     | None -> link name
     (* In [From M Require ...], M itself has a checked source range. *)
     | Some {loc = Some loc; _} when start < loc.bp && loc.bp < loc.ep && loc.ep <= last ->
       link ~pos:(spaces loc.ep) name
     | _ -> [])
  | _ -> []

let node source (node : Doc.Node.t) expr =
  let first = node.range.start.offset and last = node.range.end_.offset in
  let text = String.sub source first (last - first) in
  let events = ref [] in
  let emit start token kind file path name =
    let stop = start + String.length token in
    if first <= start && start < stop && stop <= last &&
       String.sub source start (stop - start) = token then
      events := event start stop kind file path name :: !events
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
  (* Database names also lack locations. Match the entire parsed list at
     the end of the command or tactic, never search for an identifier. *)
  let databases kind file stop ending names =
    let suffix = " " ^ String.concat " " names ^ ending in
    let start = stop - String.length suffix in
    if names <> [] && first <= start && stop <= last &&
       String.sub source start (stop - start) = suffix then
      let rec loop pos = function
        | [] -> ()
        | name :: rest ->
          emit (pos + 1) name kind file "<>" name;
          loop (pos + 1 + String.length name) rest
      in
      loop start names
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
  (* A delayed Ltac body can mention a database not yet in scope. *)
  let hint_arguments key args (loc : Loc.t) =
    let open Tacexpr in
    let hints = Genarg.rawwit G_auto.wit_hintbases in
    let rewrites = Genarg.rawwit (Genarg.wit_list Stdarg.wit_preident) in
    let known name =
      try ignore (Autorewrite.find_rewrites name); true with CErrors.UserError _ -> false
    in
    List.iter (function
      | TacGeneric (_, arg) when Genarg.has_type arg hints ->
        (match Genarg.out_gen hints arg with
         | Some names when List.for_all (fun n -> CString.Set.mem n (Hints.current_db_names ())) names ->
           databases "hintdb" (`String "") loc.ep "" names
         | _ -> ())
      | TacGeneric (_, arg) when Genarg.has_type arg rewrites ->
        (* Unlike [hintbases], a list of preidents has no intrinsic meaning.
           Require the actual ML tactic before interpreting its argument. *)
        (match (Tacenv.interp_alias key).alias_body.v with
         | TacML ({mltac_name = {mltac_plugin = "rocq-runtime.plugins.ltac"; mltac_tactic = "autorewrite"}; _}, _) ->
           let names = Genarg.out_gen rewrites arg in
           let prefix = "autorewrite with " ^ String.concat " " names in
           let stop = loc.bp + String.length prefix in
           if first <= loc.bp && stop <= loc.ep && loc.ep <= last &&
              String.sub source loc.bp (String.length prefix) = prefix && List.for_all known names then
             databases "rewritedb" (`String "") stop "" names
         | _ -> ())
      | _ -> ()) args
  in
  let bind ids = function Name id -> Id.Set.add id ids | Anonymous -> ids in
  let rec visit ~calls ?(bound=Id.Set.empty) (t : Tacexpr.raw_tactic_expr) =
    let under names = visit ~calls ~bound:(List.fold_left bind bound names) in
    let visit = visit ~calls ~bound in
    let open Tacexpr in
    match t.v with
    | TacArg (TacGeneric (_, arg)) ->
      let wit = Genarg.rawwit Ltac2_ltac1_plugin.Tac2core_ltac1.wit_ltac2in1 in
      if Genarg.has_type arg wit then
        let ids, body = Genarg.out_gen wit arg in
        ltac2 (Id.Set.of_list (List.map (fun id -> id.CAst.v) ids)) body
    | TacAtom atom ->
      (* Only primitive AST nodes have a manual target. A project-defined
         notation using the same word must keep its own destination. *)
      let primitive ev name =
        let token = if ev then "e" ^ name else name in
        Option.iter (fun (loc : Loc.t) ->
          if loc.bp + String.length token <= loc.ep then
            emit loc.bp token "primitive" (`String "Rocq") Coq_config.version token) t.loc
      in
      (match atom with
       | TacApply (true, ev, _, _) -> primitive ev "apply"
       | TacIntroPattern (ev, _) -> primitive ev "intros"
       | TacAssert (ev, _, Some _, _, _) -> primitive ev "assert"
       | TacInductionDestruct (rec_, ev, _) -> primitive ev (if rec_ then "induction" else "destruct")
       | TacRewrite (ev, _, _, _) -> primitive ev "rewrite"
       | _ -> ())
    | TacArg (TacCall {v = q, _; _}) when calls &&
        not (Libnames.qualid_is_ident q && Id.Set.mem (Libnames.qualid_basename q) bound) ->
      let key = Tacenv.locate_tactic q in
      let entry = KerName.Map.find key (Tacenv.ltac_entries ()) in
      if not entry.tac_for_ml && entry.tac_redef = [] then
        let file, path = path (KerName.modpath key) in
        exact q.loc (Libnames.string_of_qualid q) "ltac" (`String file) path
          (Id.to_string (KerName.label key))
    | TacAlias (key, args) ->
      Option.iter (hint_arguments key args) t.loc;
      if calls then begin
        (* The parser selected this exact alias. Match its module and entire
           production, not just the initial word; ambiguous productions are
           rejected by the same unique-target check as term references. *)
        let file, path = path (KerName.modpath key) in
        let production = Pp.string_of_ppcmds (Pptactic.pr_alias_key key) in
        let token = List.hd (String.split_on_char ' ' production) in
        match t.loc with
        | Some loc when loc.bp + String.length token <= loc.ep &&
                        not (String.starts_with ~prefix:"(" token) ->
          emit loc.bp token "tacnot" (`String file) path production
        | _ -> ()
      end
    | TacThen (a,b) | TacOr (a,b) | TacOrelse (a,b) -> visit a; visit b
    | TacThens (a, bs) -> visit a; List.iter visit bs
    | TacFirst ts | TacSolve ts | TacDispatch ts -> List.iter visit ts
    | TacTry t | TacRepeat t | TacProgress t | TacSelect (_, t) -> visit t
    | TacFun (names, body) -> under names body
    | TacLetIn (_, defs, body) -> under (List.map (fun (n, _) -> n.CAst.v) defs) body
    | _ -> () (* Do not cross unsupported match patterns. *)
  in
  (match expr with
   | VernacSynPure (VernacCreateHintDb (name, discriminated)) ->
     databases "hintdb" `Null last (if discriminated then " discriminated." else ".") [name]
   | VernacSynPure (VernacHints (names, _) | VernacRemoveHints (names, _)) ->
     databases "hintdb" (`String "") last "." names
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
      | "HintCreateRewriteDb" ->
        databases "rewritedb" `Null last "." [Id.to_string (argument Stdarg.wit_ident args)]
      | "HintRewrite" ->
        databases "rewritedb" (`String "") last "." (argument (Genarg.wit_list Stdarg.wit_preident) args)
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
            visit ~calls:false body
          | TacticRedefinition _ -> ()) declarations
      | "VernacTacticNotation" ->
        visit ~calls:false (argument Tacarg.wit_tactic args);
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
      | "VernacSolve" | "VernacSolveParallel" -> visit ~calls:true (argument Tacarg.wit_tactic args)
      | _ -> ())
   | _ -> ());
  !events

let events ~token (doc : Doc.t) =
  let source = doc.contents.raw in
  let resolved (n : Doc.Node.t) = function
    | (VernacSynPure (VernacCreateHintDb _ | VernacHints _ | VernacRemoveHints _
                      | VernacDeclareScope _ | VernacOpenCloseScope _
                      | VernacDefinition _ | VernacStartTheoremProof _)
      | VernacSynterp (VernacExtend _)) as expr ->
      (match Coq.State.in_state ~token ~st:n.state ~f:(node source n) expr with
       | { r = Completed (Ok events); _ } -> events
       | { r = Completed (Error _); _ } -> []
       | { r = Interrupted; _ } -> failwith "Vernacular linking interrupted")
    | _ -> []
  in
  List.concat_map (fun (n : Doc.Node.t) -> match n.ast with
    | None -> []
    | Some ast ->
      match (Coq.Ast.to_coq ast.v).v with
      | { control = []; expr; _ } -> command source n expr @ resolved n expr
      | _ -> []) doc.nodes
