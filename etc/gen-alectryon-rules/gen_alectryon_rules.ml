(* Generate dune rules for parallel alectryon processing using fcc.
   Rules are included from the alectryon-html subdir via dynamic_include,
   so dependency paths need ../ prefixing — handled by the dep printer.
   Actions use (chdir ..) to run from the project root. *)

(* -- Data types --------------------------------------------------------- *)

(* Dependencies. [`File] paths are relative to the project root;
   the printer adds the ../ prefix. [`Local] paths are relative to
   alectryon-html/ and are emitted as-is. *)
type dep =
  [ `File of string
  | `Source_tree of string
  | `Local of string
  | `Sandbox ]

(* Actions. [`Atom] is a pre-formatted sexp string for leaf actions. *)
type action =
  [ `Atom of string
  | `In_project of action
  | `Setenv of string * string * action
  | `Outputs_to of string * action
  | `Stdout_to of string * action ]

type stanza =
  [ `Rule of string list * dep list * action
  | `Alias_stanza of string * string list ]

(* -- Sexp printer ------------------------------------------------------- *)

let open_sexp fmt name = Format.fprintf fmt "@ @[<v 1>(%s" name
let close fmt = Format.fprintf fmt ")@]"
let item fmt s = Format.fprintf fmt "@ %s" s

let pp_dep fmt = function
  | `File path -> item fmt ("../" ^ path)
  | `Source_tree dir -> item fmt (Printf.sprintf "(source_tree ../%s)" dir)
  | `Local path -> item fmt path
  | `Sandbox -> item fmt "(sandbox always)"

let rec pp_action fmt = function
  | `Atom s -> item fmt s
  | `In_project a ->
    open_sexp fmt "chdir .."; pp_action fmt a; close fmt
  | `Setenv (name, value, a) ->
    open_sexp fmt (Printf.sprintf "setenv %s %s" name value);
    pp_action fmt a; close fmt
  | `Outputs_to (file, a) ->
    open_sexp fmt (Printf.sprintf "with-outputs-to %s" file);
    pp_action fmt a; close fmt
  | `Stdout_to (file, a) ->
    open_sexp fmt (Printf.sprintf "with-stdout-to %s" file);
    pp_action fmt a; close fmt

let pp_stanza fmt = function
  | `Rule (targets, deps, action) ->
    open_sexp fmt "rule";
    (match targets with
     | [t] -> item fmt (Printf.sprintf "(target %s)" t)
     | ts -> item fmt (Printf.sprintf "(targets %s)" (String.concat " " ts)));
    open_sexp fmt "deps";
    List.iter (pp_dep fmt) deps;
    close fmt;
    open_sexp fmt "action"; pp_action fmt action; close fmt;
    close fmt
  | `Alias_stanza (name, deps) ->
    open_sexp fmt "alias";
    item fmt (Printf.sprintf "(name %s)" name);
    open_sexp fmt "deps";
    List.iter (item fmt) deps;
    close fmt;
    close fmt

(* -- File discovery and naming ------------------------------------------ *)

let find_v_files dirs =
  let files = ref [] in
  let rec walk dir =
    let entries = Sys.readdir dir in
    Array.iter (fun entry ->
      let path = dir ^ "/" ^ entry in
      if Sys.is_directory path then walk path
      else if Filename.check_suffix entry ".v" then
        files := path :: !files
    ) entries
  in
  List.iter (fun dir -> if Sys.file_exists dir then walk dir) dirs;
  List.sort String.compare !files

let v_to_module path =
  let base = Filename.chop_suffix path ".v" in
  let parts = String.split_on_char '/' base in
  match parts with
  | "theories" :: rest -> "HoTT." ^ String.concat "." rest
  | "contrib" :: rest -> "HoTT.Contrib." ^ String.concat "." rest
  | _ ->
    Printf.eprintf "Warning: unexpected path %s (expected theories/ or contrib/)\n" path;
    String.concat "." parts

(* -- Dependencies --------------------------------------------------------- *)

module SSet = Set.Make (String)

(* Read the output of [rocq dep] and return a table mapping each .v file to
   the .vo files it requires directly.  Each line has the form
   "a.vo a.glob ...: a.v b.vo c.vo ...". *)
let read_direct_deps file =
  let tbl = Hashtbl.create 1024 in
  let words s = String.split_on_char ' ' s |> List.filter (( <> ) "") in
  let is_vo w = Filename.check_suffix w ".vo" in
  let ic = open_in file in
  (try
     while true do
       let line = input_line ic in
       match String.index_opt line ':' with
       | None -> ()
       | Some i ->
         let lhs = words (String.sub line 0 i) in
         let rhs = words (String.sub line (i + 1) (String.length line - i - 1)) in
         match List.find_opt is_vo lhs with
         | None -> ()
         | Some vo ->
           Hashtbl.replace tbl (Filename.chop_suffix vo ".vo" ^ ".v")
             (List.filter is_vo rhs)
     done
   with End_of_file -> close_in ic);
  tbl

(* The .vo files that fcc needs in its sandbox to check [vfile]: the
   transitive closure of its direct dependencies. *)
let vo_closure direct =
  let memo = Hashtbl.create 1024 in
  let rec go vfile =
    match Hashtbl.find_opt memo vfile with
    | Some s -> s
    | None ->
      let deps = Option.value ~default:[] (Hashtbl.find_opt direct vfile) in
      let s =
        List.fold_left (fun acc vo ->
          SSet.union acc (SSet.add vo (go (Filename.chop_suffix vo ".vo" ^ ".v"))))
          SSet.empty deps
      in
      Hashtbl.replace memo vfile s;
      s
  in
  go

(* -- Rule construction -------------------------------------------------- *)

let extraction_rule closure vfile : stanza =
  let m = v_to_module vfile in
  let json = m ^ ".v.alectryon.json" and log = m ^ ".v.fcc.log" in
  let deps = m ^ ".deps.json" in
  let fcc =
    `Atom (Printf.sprintf "(run fcc --root=%%{project_root} --no_vo --record_comments \
      --ocamlpath=etc/gen-alectryon-rules --plugin=hott-alectryon \
      %%{project_root}/%s)" vfile)
  in
  `Rule (
    [json; deps; log],
    [ `Sandbox
    ; `File vfile
    ; `File "_CoqProject"
    ; `File "etc/gen-alectryon-rules/hott-alectryon/META"
    ; `File "etc/gen-alectryon-rules/hott-alectryon/hott_alectryon.cmxs" ]
    @ List.map (fun vo -> `File vo) (SSet.elements (closure vfile)),
    `In_project (
      `Setenv ("ALECTRYON_OUTPUT", "alectryon-html/" ^ json,
        `Setenv ("HOTT_DEPS_OUTPUT", "alectryon-html/" ^ deps,
          `Outputs_to ("alectryon-html/" ^ log, fcc)))))

let rendering_rule closure vfile : stanza =
  let m = v_to_module vfile in
  let deps path = v_to_module (Filename.remove_extension path ^ ".v") ^ ".deps.json" in
  (* The renderer checks that reference targets exist, including names
     imported indirectly through Require Export. *)
  let imports = List.map (fun vo -> `Local (deps vo)) (SSet.elements (closure vfile)) in
  `Rule (
    [m ^ ".html"; m ^ ".previews.json"; m ^ ".inferred.json"; m ^ ".goals.json"],
    [ `Local (m ^ ".v.alectryon.json")
    ; `Local (deps vfile)
    ; `File "etc/gen-alectryon-rules/render-alectryon.py"
    ; `Source_tree "etc/alectryon/alectryon" ] @ imports,
    `In_project (`Atom (Printf.sprintf
      "(run python3 etc/gen-alectryon-rules/render-alectryon.py \
       alectryon-html/%s alectryon-html/%s.v.alectryon.json alectryon-html/%s.html)"
      (deps vfile) m m)))

let styled_asset ext extra : stanza =
  `Rule (["alectryon." ^ ext],
    [`File ("etc/alectryon/alectryon/assets/alectryon." ^ ext);
     `File ("etc/gen-alectryon-rules/hott." ^ ext)] @ extra,
    `Atom "(with-stdout-to %{target} (cat %{deps}))")

let site_file name = `File ("etc/gen-alectryon-rules/site/" ^ name)

let site_asset name : stanza =
  `Rule ([name], [site_file name], `Atom "(copy %{deps} %{target})")

(* Keep navigation separate from the module pages: changes to the graph or
   site template should not invalidate the individual rendering rules. *)
let index_rules files direct =
  let row file =
    let deps = Option.value ~default:[] (Hashtbl.find_opt direct file) in
    let name vo = v_to_module (Filename.chop_suffix vo ".vo" ^ ".v") in
    String.concat " " (v_to_module file :: List.map name deps)
  in
  let graph = String.concat "\n" (List.map row files) in
  [ `Rule (["imports.txt"], [],
      `Atom (Printf.sprintf "(write-file %%{target} %S)" graph))
  ; `Rule (["reader.js"], [site_file "reader.py"; `Local "imports.txt"],
      `Stdout_to ("%{target}",
        `Atom "(run python3 ../etc/gen-alectryon-rules/site/reader.py \
          %{env:GITHUB_REPOSITORY=HoTT/Coq-HoTT} %{env:GITHUB_SHA=master})"))
  ; `Rule (["index.html"; "toc.html"; "symbols.html"; "symbols.js"; "modules.js"; "declarations.js"; "browser.js"]
      @ List.map (fun file -> v_to_module file ^ ".references.json") files,
      [site_file "index.py"; site_file "declarations.py"; site_file "references.py";
       site_file "index.html"; `Local "imports.txt"] @
      List.concat_map (fun file ->
        let name = v_to_module file in
        [`File file; `Local (name ^ ".html");
         `Local (name ^ ".previews.json"); `Local (name ^ ".deps.json")]) files,
      `Atom "(run python3 ../etc/gen-alectryon-rules/site/index.py)") ]

let pygments_rule : stanza =
  `Rule (["pygments.css"], [],
    `Stdout_to ("%{target}",
      `Atom (Printf.sprintf "(run python3 -c %S)"
        "from pygments.formatters import HtmlFormatter; \
         print(HtmlFormatter(style='colorful').get_style_defs('.highlight'))")))

(* -- Main --------------------------------------------------------------- *)

let () =
  let fmt = Format.std_formatter in
  let files = find_v_files ["theories"; "contrib"] in
  (* The single argument is the output of [rocq dep] on [files]. *)
  let direct = read_direct_deps Sys.argv.(1) in
  let closure = vo_closure direct in

  let per_file_rules =
    List.concat_map (fun vfile ->
      [extraction_rule closure vfile; rendering_rule closure vfile]
    ) files
  in
  let asset_rules =
    index_rules files direct @
    [ styled_asset "css" (List.map site_file
        ["preview.css"; "timings.css"; "preferences.css"; "proof.css"; "navigation.css"])
    ; styled_asset "js" (`Local "reader.js" :: List.map site_file
        ["preview.js"; "timings.js"; "preferences.js"; "proof.js"; "search.js"; "navigation.js"])
    ; site_asset "preferences.js"
    ; site_asset "preferences.css"
    ; pygments_rule
    ; site_asset "library.css"
    ; site_asset "search.js"
    ; site_asset "graph.css"
    ; site_asset "graph-layout.js"
    ; site_asset "graph.js" ]
  in
  let umbrella =
    `Alias_stanza ("alectryon",
      ["alectryon.css"; "alectryon.js"; "pygments.css";
       "index.html"; "toc.html"; "symbols.html"; "symbols.js"; "modules.js";
       "library.css"; "search.js"; "graph.css"; "graph-layout.js"; "graph.js";
       "declarations.js"; "browser.js";
       "preferences.css"; "preferences.js"]
      @ List.map (fun vfile -> v_to_module vfile ^ ".html") files)
  in

  let all_stanzas = per_file_rules @ asset_rules @ [umbrella] in
  Format.fprintf fmt "@[<v 0>";
  List.iter (pp_stanza fmt) all_stanzas;
  Format.fprintf fmt "@]@."
