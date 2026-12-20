(* An fcc completion hook for Alectryon's coq.io.json frontend and HoTT's
   declaration metadata. Keep the original source without serializing ASTs. *)
open Fleche

module Goal = Coq.Goals.Reified_goal

let optional f = function None -> `Null | Some x -> f x
let string s = `String s
let pp (text, _) = string text

let hypothesis (h : _ Goal.hyp) =
  `Assoc [ "_type", `String "hypothesis";
           "names", `List (List.map string h.names);
           "body", optional pp h.def;
           "type", pp h.ty ]

let goal (g : _ Goal.t) =
  let fields select =
    let get t = select (snd t) in
    let hyp (h : _ Goal.hyp) = `List [optional get h.def; get h.ty] in
    `List (get g.ty :: List.map hyp g.hyps)
  in
  `Assoc [ "_type", `String "goal";
           "hott_links", fields (fun (links, _, _) -> links);
           "hott_modes", fields (fun (_, modes, _) -> modes);
           "hott_uses", fields (fun (_, _, uses) -> uses);
           "name", optional (fun n -> string (Libnames.string_of_path n)) g.info.name;
           "conclusion", pp g.ty;
           "hypotheses", `List (List.map hypothesis g.hyps) ]

let goals ~token ~uri (node : Doc.Node.t) =
  let error msg =
    failwith (Format.asprintf "%a:%a: %s" Lang.LUri.File.pp uri
                Lang.Range.pp node.range msg)
  in
  let result = Info.Goals.goals ~token ~pr:Goal_links.print ~compact:true ~st:node.state in
  match result.r with
  | Completed (Ok None) -> None
  | Completed (Ok (Some gs)) -> Some (List.map goal gs.goals)
  | Completed (Error (Anomaly { msg; _ } | User { msg; _ })) ->
    error (Coq.Pp_t.to_string msg)
  | Interrupted -> error "Goal extraction interrupted"

let document ~token (doc : Doc.t) =
  (* Flèche's offsets are UTF-8 byte offsets, just like String.sub.  Keep
     gaps between nodes and trailing text so the source round-trips. *)
  let source = doc.contents.raw in
  let length = String.length source in
  let slice i j = `String (String.sub source i (j - i)) in
  let text i j acc =
    if i = j then acc
    else `Assoc [ "_type", `String "text"; "contents", slice i j ] :: acc
  in
  let add_node (pos, acc) (node : Doc.Node.t) =
    (* The initialization feedback node covers the first line, which may
       overlap the first command. Neither it nor EOF is a sentence. *)
    match node.ast with
    | None -> pos, acc
    | Some ast ->
      let start = node.range.start.offset in
      let stop = node.range.end_.offset in
      (* Flèche measures the delta in Gc.major_words, not live heap size. *)
      let allocated = match node.info.stats with
        | Some { cache_hit = false; stats; _ } ->
          `Int (int_of_float stats.memory * (Sys.word_size / 8))
        | _ -> `Null
      in
      let focused = goals ~token ~uri:doc.uri node in
      let sentence =
        `Assoc [ "_type", `String "sentence";
                 "hott_allocated", allocated;
                 "contents", slice start stop;
                 "messages", `List [];
                 "hott_inferred", `List (Inferred.extract ~token source node ast.v);
                 "hott_snapshot", `Bool (Stdlib.Option.is_some focused);
                 "goals", `List (Stdlib.Option.value ~default:[] focused) ]
      in
      stop, sentence :: text pos start acc
  in
  let pos, acc = List.fold_left add_node (0, []) doc.nodes in
  `List [`List (List.rev (text pos length acc))]

let completed ~io:_ ~token ~(doc : Doc.t) =
  (* Flèche also calls completion hooks on failed or recovered documents.
     Leave reporting those errors to fcc; do not publish partial output. *)
  match doc.completed with
  | Yes _ when not (List.exists Lang.Diagnostic.is_error (Doc.diags doc)) ->
    Yojson.Basic.to_file (Sys.getenv "HOTT_DEPS_OUTPUT") (Declaration_graph.graph ~token doc);
    Yojson.Basic.to_file (Sys.getenv "ALECTRYON_OUTPUT") (document ~token doc)
  | _ -> ()

let () =
  Declaration_graph.listen ();
  Theory.Register.Completed.add completed
