(* One fcc input per process. Collect source occurrences while checking,
   then direct kernel dependencies after sections are discharged. *)
open Fleche
open Names

let occurrences : Yojson.Basic.t list ref = ref []
let seen : (Yojson.Basic.t, unit) Hashtbl.t = Hashtbl.create 512

(* Several events (e.g. [ind] and [rec]) can identify one declaration. Do
   not choose between different locations for the same name. *)
let proofs = Hashtbl.create 32
let locations = Hashtbl.create 128
let section_variables = Hashtbl.create 32

let record_location locations path name span =
  let key = if path = "<>" then name else path ^ "." ^ name in
  match Hashtbl.find_opt locations key with
  | None -> Hashtbl.add locations key (Some span)
  | Some other when other <> Some span -> Hashtbl.replace locations key None
  | _ -> ()

let feedback (event : Feedback.feedback) =
  let add loc kind file path name =
    let start, stop = Loc.unloc loc in
    let item = `List [ `Int start; `Int stop; `String (String.trim kind);
                       file; `String path; `String name ] in
    if not (Hashtbl.mem seen item) then begin
      Hashtbl.add seen item ();
      occurrences := item :: !occurrences
    end
  in
  match event.contents with
  | GlobDef (loc, name, path, kind) ->
    add loc kind `Null path name;
    let span = Loc.unloc loc in
    if String.trim kind = "prf" then Hashtbl.replace proofs span ();
    (match String.trim kind with
     | "sec" | "mod" | "not" | "abbrev" | "binder" -> ()
     | "var" ->
       (* ComAssumption also reports global axioms in sections as variables.
          Their kernel names contain the module but not the section. *)
       record_location section_variables (DirPath.to_string (Lib.current_dirpath false)) name span
     | _ -> record_location locations path name span)
  | GlobRef (loc, file, path, name, kind) -> add loc kind (`String file) path name
  | _ -> ()

let listen () =
  Dumpglob.push_output Feedback;
  ignore (Feedback.add_feeder feedback)

module Offsets = Map.Make (Int)

(* Use lexer and command boundaries, not a regexp over the source. Keep only
   the nearest doc comment separated from the command by whitespace, and
   exclude headings. Neither ordinary comments nor commands are skipped. *)
let source_info (doc : Doc.t) =
  let source = doc.contents.raw in
  let comments = List.fold_left (fun index ((start, stop), _) ->
      Offsets.add stop start index) Offsets.empty doc.comments in
  let commands = List.fold_left (fun index (node : Doc.Node.t) ->
      match node.ast with
      | None -> index
      | Some _ -> Offsets.add node.range.start.offset node.range.end_.offset index)
      Offsets.empty doc.nodes in
  let documentation start =
    match Offsets.find_last_opt (fun stop -> stop <= start) comments with
    | Some (stop, pos) when String.trim (String.sub source stop (start - stop)) = "" ->
      let text = String.sub source pos (stop - pos) in
      if String.starts_with ~prefix:"(** " text || String.starts_with ~prefix:"(**\n" text then
        let body = String.trim (String.sub text 3 (String.length text - 5)) in
        if body = "" || String.starts_with ~prefix:"*" body then [] else ["doc", `String body]
      else []
    | _ -> []
  in
  fun kind name ->
    let location = match Hashtbl.find_opt locations name with
      | None when kind = "assumption" -> Hashtbl.find_opt section_variables name
      | other -> other
    in
    match location with
    | Some (Some (start, stop)) ->
      (match Offsets.find_last_opt (fun pos -> pos <= start) commands with
       | Some (pos, last) when start < stop && stop <= last ->
         ("source", `List [`Int start; `Int stop]) :: documentation pos
       | _ -> [])
    | _ -> []

(* A case or a primitive projection embeds its head in metadata, not in
   the immediate children visited by Constr.fold. *)
let rec collect acc term =
  let add r = GlobRef.Set_env.add r acc in
  let acc = match Constr.kind term with
    | Const (c, _) -> add (ConstRef c)
    | Ind (i, _) -> add (IndRef i)
    | Construct (c, _) -> add (ConstructRef c)
    | Proj (p, _, _) -> add (ConstRef (Projection.constant p))
    | Case (ci, _, _, _, _, _, _) -> add (IndRef ci.ci_ind)
    | _ -> acc
  in
  Constr.fold collect acc term

(* Follow Rocq's [About] for implicit binders and universe names. Use the
   final state so the signature includes discharged section parameters. *)
let signatures env r typ =
  let universes = Printer.universe_binders_with_opt_names (Environ.universes_of_global env r) None in
  let sigma = Evd.from_ctx (UState.of_names universes) in
  let typ = Arguments_renaming.rename_type env typ r in
  let impargs = Impargs.(implicits_of_global r |> select_stronger_impargs
                         |> List.map binding_kind_of_status) in
  let flags = PrintingFlags.current () in
  let print flags =
    let printer = Printer.pr_ltype_env ~flags ~impargs in
    Option.map Pp.string_of_ppcmds (Printer.safe_extern_wrapper printer env sigma typ)
  in
  let normal = match print flags with
    | Some text -> text
    | None ->
      let flags = PrintingFlags.make_raw flags in
      Pp.string_of_ppcmds (Printer.pr_ltype_env ~flags env sigma typ)
  in
  (* Avoid changing global printer options or rechecking the declaration. *)
  let variants = [
    "Implicit arguments", {flags with extern = {flags.extern with implicits = true}};
    "Universes", {flags with detype = {flags.detype with universes = true}};
    "Without notation", {flags with extern = {flags.extern with notations = false}};
  ] in
  let variants = List.filter_map (fun (label, flags) ->
    match print flags with
    | Some text when text <> normal -> Some (label, `String text)
    | _ -> None) variants in
  ("signature", `String normal) :: (if variants = [] then [] else ["variants", `Assoc variants])

let declarations ~syntax ~source_info ~opaque_access =
  let env = Global.env () in
  let file = Global.current_dirpath () in
  let local mp = DirPath.equal file (ModPath.dp mp) in
  let packet (mind, index) = (Environ.lookup_mind mind env).mind_packets.(index) in
  let qualified mp id = ModPath.to_string mp ^ "." ^ Id.to_string id in
  let name = function
    | GlobRef.ConstRef c -> KerName.to_string (Constant.user c)
    | IndRef i -> qualified (Ind.modpath i) (packet i).mind_typename
    | ConstructRef (i, k) -> qualified (Ind.modpath i) (packet i).mind_consnames.(k-1)
    | VarRef id -> Id.to_string id
  in
  let refs term =
    collect GlobRef.Set_env.empty term |> GlobRef.Set_env.elements
    |> List.map (fun r -> `String (name r)) |> fun xs -> `List xs
  in
  (* Use the same query as Print Assumptions. Walking our displayed edges
     would miss sealed proofs, generated constants and typing flags. *)
  let assumptions r =
    let st = Conv_oracle.get_transp_state (Environ.oracle env) in
    let objects = Assumptions.assumptions opaque_access st [r] in
    let describe = function
      | Printer.Axiom (Constant c, _) -> name (ConstRef c)
      | Axiom (Positive m, _) -> "Unchecked positivity: " ^ MutInd.to_string m
      | Axiom (Guarded r, _) -> "Unchecked guardedness: " ^ name r
      | Axiom (TypeInType r, _) -> "Type in type: " ^ name r
      | Axiom (UIP m, _) -> "UIP: " ^ MutInd.to_string m
      | Variable id -> Id.to_string id
      | Opaque c | Transparent c -> name (ConstRef c)
    in
    `List (Printer.ContextObjectMap.bindings objects
           |> List.map (fun (obj, _) -> `String (describe obj)))
  in
  let prefix = DirPath.to_string file ^ "." in
  let node r kind typ body =
    let key = name r in
    let local_name = String.sub key (String.length prefix) (String.length key - String.length prefix) in
    let fields = [ "kind", `String kind; "type", refs typ; "body", body ] in
    (* Some record constructors have no explicit source identifier. Keep
       the actual parent instead of inferring it from a Build_ prefix. *)
    let extra = match r with
      | ConstructRef (ind, _) -> ["parent", `String (name (IndRef ind))]
      | ConstRef _ ->
        (match Hashtbl.find_opt locations local_name with
         | Some (Some span) when Hashtbl.mem proofs span -> ["assumptions", assumptions r]
         | _ -> [])
      | _ -> []
    in
    key, `Assoc (fields @ signatures env r typ @ extra @ source_info kind local_name)
  in
  let constant c (cb : Declarations.constant_body) acc =
    if not (local (Constant.modpath c)) then acc else
    let kind = match cb.const_body with
      | Def _ -> "definition" | OpaqueDef _ -> "opaque" | Undef _ -> "assumption"
      | Primitive _ -> "primitive" | Symbol _ -> "symbol"
    in
    let body = match Global.body_of_constant_body opaque_access cb with
      | None -> `Null
      | Some (term, _, _) -> refs term
    in
    node (ConstRef c) kind cb.const_type body :: acc
  in
  let inductives mind (mb : Declarations.mutual_inductive_body) acc =
    if not (local (MutInd.modpath mind)) then acc else
    let add kind r nodes =
      let typ, _ = Typeops.type_of_global_in_context env r in
      node r kind typ `Null :: nodes
    in
    CArray.fold_left_i (fun i nodes (ib : Declarations.one_inductive_body) ->
      let ind = mind, i in
      let nodes = add "inductive" (IndRef ind) nodes in
      CArray.fold_left_i (fun j nodes _ ->
        add "constructor" (ConstructRef (ind, j + 1)) nodes
      ) nodes ib.mind_consnames
    ) acc mb.mind_packets
  in
  let nodes = Environ.fold_constants constant env [] |> Environ.fold_inductives inductives env in
  `Assoc ["module", `String (DirPath.to_string file);
          "nodes", `Assoc (List.sort (fun (a,_) (b,_) -> String.compare a b) nodes);
          "libraries", `List (List.map (fun dp -> `String (DirPath.to_string dp)) (Library.loaded_libraries ()));
          "occurrences", `List (List.rev_append !occurrences syntax)]

(* Obtain access to opaque proofs through the vernacular API, in the checked
   document's state. This does not require loading a .vo for the document. *)
let run syntax source_info st =
  let open Vernactypes in
  let interp = (Coq.State.to_coq st).interp in
  let cmd = typed_vernac_gen {ignore_state with opaque_access = OpaqueAccess.Access}
      (fun {opaque_access; _} -> no_state, declarations ~syntax ~source_info ~opaque_access) in
  snd (run cmd {no_state with prog = interp.program; proof = interp.lemmas})

(* Look up standalone [ident] references in prose in the state before the
   comment. Do not resolve a forward reference against a later declaration,
   or mistake a proof-local variable for a global with the same name. *)
let prose ~token (doc : Doc.t) =
  let states = List.fold_left (fun states (node : Doc.Node.t) ->
      Offsets.add node.range.end_.offset node.state states) Offsets.empty doc.nodes in
  let pattern = Str.regexp "\\[\\([a-zA-Z_][a-zA-Z_0-9'.]*\\)\\]" in
  List.concat_map (fun ((start, stop), _) ->
    let text = String.sub doc.contents.raw start (stop - start) in
    if not (String.starts_with ~prefix:"(**" text && String.contains text '[') then [] else
    let st = match Offsets.find_last_opt (fun pos -> pos <= start) states with
      | Some (_, st) -> st | None -> doc.root in
    let rec lookup pos acc =
      match Str.search_forward pattern text pos with
      | exception Not_found -> acc
      | _ ->
        let word = Str.matched_group 1 text and next = Str.match_end () in
        let a = start + Str.group_beginning 1 and b = start + Str.group_end 1 in
        let acc = try
          let r = Nametab.locate (Libnames.qualid_of_string word) in
          let file, name = Goal_links.destination r in
          `List [`Int a; `Int b; `String "docref"; `String file; `String "<>"; `String name] :: acc
        with Not_found -> acc in
        lookup next acc
    in
    if Option.has_some (Coq.State.lemmas ~st) then [] else
    match Coq.State.in_state ~token ~st ~f:(lookup 0) [] with
    | { r = Completed (Ok events); _ } -> events
    | { r = Completed (Error _); _ } -> []
    | { r = Interrupted; _ } -> failwith "Documentation lookup interrupted") doc.comments

let graph ~token (doc : Doc.t) =
  let st = List.fold_left (fun _ node -> Doc.Node.state node) doc.root doc.nodes in
  let syntax = Vernacular.events ~token doc @ prose ~token doc in
  let result = Coq.State.in_state ~token ~st ~f:(run syntax (source_info doc)) st in
  match result.r with
  | Completed (Ok json) -> json
  | Completed (Error (Anomaly { msg; _ } | User { msg; _ })) ->
    failwith (Coq.Pp_t.to_string msg)
  | Interrupted -> failwith "Dependency extraction interrupted"
