(* Keep the identity of global references when printing terms.
   Do not try to resolve arbitrary strings or variables by spelling. *)
open Names

let destination r =
  let mp = match r with
    | GlobRef.VarRef _ -> raise Not_found
    | ConstRef c -> Constant.modpath c
    | IndRef i -> Ind.modpath i
    | ConstructRef c -> Construct.modpath c
  in
  (* Nametab includes open sections. Only the kernel module path belongs
     in a declaration name, even for an axiom introduced inside a section. *)
  let file, modules = Lib.split_modpath mp in
  let id = Libnames.basename (Nametab.path_of_global r) in
  let path = DirPath.make (id :: modules) in
  DirPath.to_string file, DirPath.to_string path

(* The externalizer chooses the shortest unambiguous name in this context.
   Track the actual qualid objects returned, not other uses of the same text. *)
let tagged ?(locals=Id.Set.empty) ?(value=false) ?(limit=max_int) ~flags env sigma term =
  let refs = ref [] and remaining = ref limit in
  let original = Constrextern.get_extern_reference () in
  let remember ?loc vars r =
    decr remaining;
    if !remaining < 0 then raise Not_found;
    let q = original ?loc vars r in
    refs := (q, r) :: !refs;
    q
  in
  let expr =
    Constrextern.set_extern_reference remember;
    Fun.protect ~finally:(fun () -> Constrextern.set_extern_reference original)
      (fun () ->
         if value then Constrextern.extern_constr ~flags env sigma term
         else Constrextern.extern_type ~goal_concl_style:true ~flags env sigma term)
  in
  let flags = Ppconstr.of_printing_flags flags in
  let destinations = Hashtbl.create 16 in
  (* Goal-style detyping freshens bound variables away from all names in
     the goal environment. Thus a bare variable CRef can be checked against
     the actual Var nodes of this term. Never do this for inferred terms,
     or use the printed text to resolve a reference. *)
  let resolve q =
    match List.assq_opt q !refs with
    | Some (GlobRef.VarRef id) when Id.Set.mem id locals -> `Null, Id.to_string id
    | Some r -> let file, name = destination r in `String file, name
    | None ->
      let id = Libnames.qualid_basename q in
      if not (Libnames.qualid_is_ident q && Id.Set.mem id locals) then raise Not_found;
      `Null, Id.to_string id
  in
  let rec print sep after level expr =
    let text = Ppconstr.modular_constr_pr ~flags print sep after level expr in
    match expr.CAst.v with
    | Constrexpr.CRef (q, _) ->
      if Hashtbl.length destinations >= limit then raise Not_found;
      (try
         let file, name = resolve q in
         let tag = "hott:" ^ string_of_int (Hashtbl.length destinations) in
         Hashtbl.add destinations tag (Libnames.string_of_qualid q, file, name);
         Pp.tag tag text
       with Not_found -> text)
    | _ -> text
  in
  print Pp.mt None Ppconstr.ltop expr, destinations

(* Format tags have zero display width. Record offsets only after line breaking,
   and only when the range really is the full printed identifier. *)
let render (pp, destinations) =
  let buf = Buffer.create 128 in
  let fmt = Format.formatter_of_buffer buf in
  let { Format.margin; max_indent } = Format.pp_get_geometry Format.str_formatter () in
  Format.pp_set_geometry fmt ~margin ~max_indent;
  let starts = Hashtbl.create 8 and spans = ref [] in
  let mark_open_stag = function
    | Format.String_tag tag when Hashtbl.mem destinations tag ->
      Hashtbl.replace starts tag (Buffer.length buf); ""
    | _ -> ""
  and mark_close_stag = function
    | Format.String_tag tag when Hashtbl.mem starts tag ->
      let label, file, name = Hashtbl.find destinations tag in
      let stop = Buffer.length buf in
      let start = stop - String.length label in
      if start >= Hashtbl.find starts tag && Buffer.sub buf start (stop-start) = label then
        spans := `List [`Int start; `Int stop; file; `String name] :: !spans;
      ""
    | _ -> ""
  in
  Format.pp_set_formatter_stag_functions fmt
    { (Format.pp_get_formatter_stag_functions fmt ()) with mark_open_stag; mark_close_stag };
  Format.pp_set_mark_tags fmt true;
  Format.fprintf fmt "@[%a@]@?" Pp.pp_with pp;
  Buffer.contents buf, `List (List.rev !spans)

let display_modes (flags : PrintingFlags.t) = [
  "Implicit arguments", {flags with extern = {flags.extern with implicits = true}};
  "Universes", {flags with detype = {flags.detype with universes = true}};
  "Without notation", {flags with extern = {flags.extern with notations = false}};
]

let print_default ~token ~locals env sigma term =
  let f term = render (tagged ~locals ~flags:(PrintingFlags.current ()) env sigma term) in
  match Coq.Protect.eval ~token ~f term with
  | { r = Completed (Ok result); _ } -> result
  | { r = Completed (Error _); _ } ->
    let flags = PrintingFlags.make_raw (PrintingFlags.current ()) in
    Pp.string_of_ppcmds (Printer.pr_letype_env ~flags env sigma term), `List []
  | { r = Interrupted; _ } -> failwith "Goal printing interrupted"

(* Use the actual local context, even if the default text is identical to
   a previous goal. Deduplicate printed strings, never the input terms. *)
let print ~token env sigma term =
  let locals = Termops.collect_vars sigma term in
  let text, links = print_default ~token ~locals env sigma term in
  let alternative (label, flags) =
    let f term = render (tagged ~locals ~limit:512 ~flags env sigma term) in
    match Coq.Protect.eval ~token ~f term with
    | { r = Completed (Ok (s, refs)); _ } when s <> text && String.length s <= 16384 ->
      Some (label, `List [`String s; refs])
    | { r = Completed _; _ } -> None
    | { r = Interrupted; _ } -> failwith "Goal printing interrupted"
  in
  let modes = List.filter_map alternative (display_modes (PrintingFlags.current ())) in
  (* Include implicit dependencies of section constants, even if there is
     no corresponding visible token in any of the printed forms. *)
  let uses = Termops.global_vars_set env sigma term |> Id.Set.elements in
  text, (links, `Assoc modes, `List (List.map (fun id -> `String (Id.to_string id)) uses))
