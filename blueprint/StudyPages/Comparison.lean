module

public import VersoManual
public import Comparisons.Explorer

/-!
# Comparisons of theories

Block commands for a page about a topic. Each takes an `Explorer.Exhibit` of
`Comparisons/Explorer.lean`, by name, and prints a part of it, so the tables of a page are computed
from the comparison and cannot drift from it.

* `{predictions Explorer.freeChoice}`: for each sentence, what every theory says in every scenario.
  Scenarios in which the theories differ are marked.
* `{judgments Explorer.freeChoice}`: the published judgments, and which theories fit each.
* `{assumptions Explorer.freeChoice}`: what the predictions rest on.
* `{uncovered Explorer.freeChoice}`: what bears on the theories and is not covered.
* `{references "fox-2007, aloni-2022"}`: entries of `references.bib`.

Citations are read from `references.bib` when the page is generated.
-/

open Verso Doc Elab ArgParse
open Verso.Genre Manual
open Lean

public section

namespace StudyPages

/-! ### The bibliography -/

/-- An entry of `references.bib`, as far as a page prints it. -/
structure BibEntry where
  /-- The family names of the authors. -/
  authors : List String
  /-- The year. -/
  year : String
  /-- The title. -/
  title : String
  /-- The journal, book, publisher or school. -/
  venue : String
  /-- The volume and pages, as far as the entry has them. -/
  place : String
  /-- The DOI, empty when the entry has none. -/
  doi : String

/-- Replaces the TeX the entries use for accents and emphasis, and drops braces. -/
def plainTeX (s : String) : String :=
  let s := [("{\\v{z}}", "ž"), ("\\'{e}", "é"), ("{\\r{a}}", "å"),
    ("\\r{a}", "å"), ("\\textit", ""), ("\\emph", ""), ("--", "–"), ("'", "’")].foldl
    (fun s (a, b) ↦ s.replace a b) s
  (s.replace "{" "").replace "}" ""

/-- The entry with a key. -/
def bibEntry (bib key : String) : Option BibEntry := do
  let entry :: _ := (bib.splitOn ("{" ++ key ++ ",\n")).drop 1 | none
  let lines := (entry.splitOn "\n}").headD "" |>.splitOn "\n"
  let raw (f : String) : String := (lines.findSome? fun l ↦
    match l.splitOn " = {" with
    | name :: rest => if name.trimAscii == f && !rest.isEmpty then
        some <| ((" = {".intercalate rest).trimAsciiEnd.dropEndWhile ',').dropEnd 1 |>.copy
      else none
    | [] => none).getD ""
  let field (f : String) := plainTeX (raw f)
  let vol := field "volume" ++ (if (field "number").isEmpty then "" else s!"({field "number"})")
  let first (fs : List String) := (fs.map field).find? (!·.isEmpty) |>.getD ""
  return {
    authors := ((raw "author").splitOn " and ").map fun a ↦ plainTeX ((a.splitOn ",").headD a)
    year := field "year"
    title := field "title"
    venue := first ["journal", "booktitle", "publisher", "school", "howpublished"]
    place := ", ".intercalate ([vol, field "pages"].filter (!·.isEmpty))
    doi := field "doi" }

/-- Names joined as in a citation. -/
def joinNames : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | a :: as => s!"{a}, {joinNames as}"

/-- The entry cited by author and year. -/
def BibEntry.cite (e : BibEntry) : String := s!"{joinNames e.authors} {e.year}"

/-- Reads `references.bib`, from this package or from the root. -/
def readBib : IO String := do
  let some path ← [(".." : System.FilePath) / "references.bib", "references.bib"].findM?
      (·.pathExists) | throw <| .userError "references.bib not found"
  IO.FS.readFile path

/-! ### Printing -/

open Verso.Output (Html)
open Verso.Output.Html

/-- Text in which `*…*` is emphasis. -/
def emph (s : String) : Html :=
  .seq <| ((s.replace "'" "’").splitOn "*").toArray.mapIdx fun i (t : String) ↦
    if i % 2 = 1 then html%{<em>{t}</em>} else .text t

/-- What the pages call each of `Explorer.outcomes`, with a class for its color. -/
def outcomeWords : Array (String × String) :=
  #[("true", "t"), ("false", "f"), ("true and false", "n"), ("neither", "n"),
    ("undefined, true", "u"), ("undefined, false", "u"), ("undefined, true and false", "u"),
    ("undefined", "u")]

private def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
private def arr (j : Json) (k : String) : Array Json :=
  (j.getObjVal? k >>= Json.getArr?).toOption.getD #[]
private def nats (j : Json) (k : String) : Array Nat :=
  (j.getObjValAs? (Array Nat) k).toOption.getD #[]
private def strs (j : Json) (k : String) : Array String :=
  (j.getObjValAs? (Array String) k).toOption.getD #[]

/-- The outcomes and fits of each theory without additions. -/
private def bare (x : Json) : Array Json :=
  (arr x "variants").map fun v ↦ (v.getArr?.toOption.getD #[]).getD 0 .null

/-- One table for each sentence. -/
def predictionsHtml (x : Json) : Html :=
  let names := (arr x "theories").map (str · "name")
  let outs := (bare x).map (nats · "out")
  let used := outs.flatten
  let legend := " ".intercalate <|
    ["Shaded rows are those where the theories differ."] ++
    (if used.contains 2 then ["“True and false” is both at once."] else []) ++
    (if used.contains 3 then ["“Neither” is a truth-value gap without presupposition failure."] else []) ++
    (if used.any (· ≥ 4) then ["“Undefined” is presupposition failure" ++
      (if used.any fun o ↦ o == 4 || o == 5 then ", given with the truth value the theory still assigns."
        else ".")] else [])
  let tables := (arr x "sentences").map fun s ↦
    let row (c : Nat) (scenario : String) : Html :=
      let os := outs.map (·.getD c 0)
      let cls := if os.all (· == os.getD 0 0) then "agree" else "differ"
      html%{<tr class={cls}><th scope="row">{scenario}</th>{os.map fun o ↦
        let (w, k) := outcomeWords.getD o ("?", "n")
        html%{<td class={k}>{w}</td>} }</tr>}
    let form := str s "form"
    html%{<div class="predictions"><table>
      <caption><em>{(str s "text").replace "'" "’"}</em>{if form.isEmpty then "" else s!" ({form})"}</caption>
      <thead><tr><td></td>{names.map fun (n : String) ↦ html%{<th scope="col">{n}</th>} }</tr></thead>
      <tbody>{((nats s "cases").zip (strs s "scenarios")).map fun (c, n) ↦ row c n}</tbody>
      </table></div>}
  .seq (tables.push html%{<p class="legend">{legend}</p>})

/-- The judgments, each with the theories that fit it. -/
def judgmentsHtml (bib : String) (x : Json) : Except String Html := do
  let names := (arr x "theories").map (str · "name")
  let fits := (bare x).map (arr · "fit")
  let items ← (arr x "evidence").mapIdxM fun i e ↦ do
    let some b := bibEntry bib (str e "key") | throw s!"no bibliography entry {str e "key"}"
    let of (p : Json → Bool) : List String :=
      ((names.zip fits).filter fun (_, f) ↦ p (f.getD i .null)).toList.map Prod.fst
    let line (label : String) (ts : List String) : Html :=
      if ts.isEmpty then .empty else
        html%{<div class="fit"><b>{label}</b>{" " ++ ", ".intercalate ts}</div>}
    let onlyIf := (names.zip fits).toList.filterMap fun (n, f) ↦
      ((f.getD i .null).getObjValAs? String "onlyIf").toOption.map fun c ↦ s!"{n}, only if {c}"
    return html%{<li>
      <div><b>{(str e "name") ++ "."}</b>{" "}<em>{(str e "sentence").replace "'" "’"}</em>{s!" ({b.cite}, {str e "place"})"}</div>
      <div>{emph (str e "report")}</div>
      {line "Fits:" (of (· == .str "fits"))}
      {line "Does not fit:" (of (· == .str "clashes"))}
      {line "Fits on a condition:" onlyIf}
      {line "Not worked out for:" (of (· == .str "silent"))}
      <div class="bearing">{emph (str e "bearing")}</div></li>}
  return html%{<ul class="judgments">{items}</ul>}

/-- A list of remarks. -/
def remarksHtml (xs : Array String) : Html :=
  html%{<ul>{xs.map fun s ↦ html%{<li>{emph s}</li>} }</ul>}

/-- A list of references. -/
def referencesHtml (bib : String) (keys : List String) : Except String Html := do
  let items ← keys.mapM fun k ↦ do
    let some e := bibEntry bib k | throw s!"no bibliography entry {k}"
    let rest := ", ".intercalate ([e.venue, e.place].filter (!·.isEmpty))
    return html%{<li>{s!"{e.cite}. {e.title}."}{if rest.isEmpty then "" else s!" {rest}."}
      {if e.doi.isEmpty then .empty else
        html%{{" "}<a href={s!"https://doi.org/{e.doi}"}>{s!"doi:{e.doi}"}</a>} }</li>}
  return html%{<ul class="references">{items.toArray}</ul>}

/-- A part of a comparison. -/
inductive ComparisonPart where
  | predictions
  | judgments
  | assumptions
  | uncovered
  | references
  deriving ToJson, FromJson

block_extension Block.comparison (part : ComparisonPart) (content : String) where
  data := toJson (part, content)
  traverse _ _ _ := pure none
  toTeX := none
  extraCss := [r##"
.predictions { overflow-x: auto; margin: 1.25rem 0; }
.predictions table { border-collapse: collapse; font-size: 0.92em; }
.predictions caption { text-align: left; padding-bottom: 0.35rem; }
.predictions th, .predictions td { padding: 0.3rem 0.7rem; text-align: left; vertical-align: top; }
.predictions thead th { border-bottom: 1px solid #333; }
.predictions tbody th { font-weight: normal; }
.predictions tr.differ { background: #eef2fb; }
.predictions tr.differ th { font-weight: 600; }
.predictions td.u { font-style: italic; }
.legend { font-size: 0.92em; }
.judgments li { margin: 0.9rem 0; }
.judgments .bearing { font-size: 0.92em; color: #444; }
.references { padding-left: 1.2rem; }
.references a { overflow-wrap: anywhere; }
"##]
  toHtml :=
    some <| fun _ _ _ data _ => do
      let .ok (part, content) := FromJson.fromJson? (α := ComparisonPart × String) data
        | reportError "Malformed comparison"; return .empty
      let bib ← (readBib : IO String)
      let result : Except String Html := do
        match part with
        | .references => referencesHtml bib ((content.splitOn ",").map (·.trimAscii.copy))
        | .predictions => return predictionsHtml (← Json.parse content)
        | .judgments => judgmentsHtml bib (← Json.parse content)
        | .assumptions => return remarksHtml (strs (← Json.parse content) "assumed")
        | .uncovered => return remarksHtml (strs (← Json.parse content) "missing")
      match result with
      | .ok h => return h
      | .error e => reportError e; return .empty

/-- The comparison a command prints from. -/
structure ComparisonName where
  /-- The `Explorer.Exhibit`. -/
  exhibit : Ident

/-- The keys `{references}` prints. -/
structure ReferenceKeys where
  /-- Keys of `references.bib`, separated by commas. -/
  keys : String

meta instance : FromArgs ComparisonName DocElabM where
  fromArgs := ComparisonName.mk <$> .positional `comparison .ident

meta instance : FromArgs ReferenceKeys DocElabM where
  fromArgs := ReferenceKeys.mk <$> .positional `keys .string

/-- Prints what every theory of a comparison predicts. -/
@[block_command]
meta def predictions : BlockCommandOf ComparisonName
  | { exhibit } => ``(Verso.Doc.Block.other (Block.comparison ComparisonPart.predictions
      (Lean.Json.compress (Explorer.Exhibit.toJson $exhibit))) #[])

/-- Prints the judgments of a comparison. -/
@[block_command]
meta def judgments : BlockCommandOf ComparisonName
  | { exhibit } => ``(Verso.Doc.Block.other (Block.comparison ComparisonPart.judgments
      (Lean.Json.compress (Explorer.Exhibit.toJson $exhibit))) #[])

/-- Prints what the predictions of a comparison assume. -/
@[block_command]
meta def assumptions : BlockCommandOf ComparisonName
  | { exhibit } => ``(Verso.Doc.Block.other (Block.comparison ComparisonPart.assumptions
      (Lean.Json.compress (Explorer.Exhibit.toJson $exhibit))) #[])

/-- Prints what a comparison does not cover. -/
@[block_command]
meta def uncovered : BlockCommandOf ComparisonName
  | { exhibit } => ``(Verso.Doc.Block.other (Block.comparison ComparisonPart.uncovered
      (Lean.Json.compress (Explorer.Exhibit.toJson $exhibit))) #[])

/-- Prints entries of the bibliography. -/
@[block_command]
meta def references : BlockCommandOf ReferenceKeys
  | { keys } => ``(Verso.Doc.Block.other (Block.comparison ComparisonPart.references $(quote keys)) #[])

end StudyPages
