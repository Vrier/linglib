module

public import VersoManual

/-!
# Numbered examples from Linglib's data

The block command `{examples KratzerShimoyama2002 "ex16"}` prints examples of a study in
interlinear form: the paper's number, the judgment mark, the words over their glosses, and the
translation. It reads them from `Linglib/Data/Examples/{AuthorYear}.json`, so a page cannot drift
from the data the study's theorems are about, and an identifier the file does not have is an error.
Several identifiers are separated by commas. With `(gloss := false)` the gloss line is left out, and
with `(readings := true)` the readings follow, each with whether the sentence has it.
-/

open Verso Doc Elab ArgParse
open Verso.Genre Manual
open Lean

public section

namespace StudyPages

/-- An example as a page prints it. -/
structure PrintedExample where
  /-- The number of the example in the paper, with its parentheses. -/
  number : String
  /-- The judgment mark, empty for an acceptable example. -/
  mark : String
  /-- The expression. -/
  text : String
  /-- The scenario the paper gives, empty when it gives none. -/
  context : String
  /-- The words paired with their glosses, empty when the page leaves them out. -/
  words : Array (String × String)
  /-- The translation, empty when the paper gives none. -/
  translation : String
  /-- The readings paired with whether the sentence has them, empty when the page leaves them out. -/
  readings : Array (String × Bool)
  deriving FromJson

/-- The mark of a judgment, as in `scripts/judgments.py`. -/
meta def markOf : String → Except String String
  | "acceptable" => .ok ""
  | "marginal" => .ok "?"
  | "questionable" => .ok "??"
  | "unacceptable" => .ok "#"
  | "nearlyUngrammatical" => .ok "?*"
  | "ungrammatical" => .ok "*"
  | "variable" => .ok "%"
  | j => .error s!"unknown judgment '{j}'"

/-- One entry of a data file as the fields of a `PrintedExample`. -/
meta def readExample (gloss readings : Bool) (j : Json) : Except String Json := do
  let str (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
  let rs ← if readings then j.getObjValAs? (Array Json) "readings" else pure #[]
  let rs ← rs.mapM fun r ↦ do
    pure (← r.getObjValAs? String "name", (← r.getObjValAs? String "judgment") == "acceptable")
  return .mkObj [
    ("number", ← (← j.getObjVal? "source").getObjVal? "paperLabel"),
    ("mark", .str (← markOf (← j.getObjValAs? String "judgment"))),
    ("text", ← j.getObjVal? "primaryText"),
    ("context", .str (str "context")),
    ("words", ← if gloss then j.getObjVal? "glossedTokens" else pure (.arr #[])),
    ("translation", .str (str "translation")),
    ("readings", toJson rs)]

block_extension Block.examples (xs : String) where
  data := .str xs
  traverse _ _ _ := pure none
  toTeX := none
  extraCss := [r##"
.ling-examples { margin: 1.25rem 0; }
.ling-example { display: grid; grid-template-columns: 3.4rem 1.4rem minmax(0, 1fr); margin: 0.7rem 0; }
.ling-example .mark { text-align: right; padding-right: 0.25rem; }
.ling-example .words { display: flex; flex-wrap: wrap; column-gap: 0.8rem; row-gap: 0.4rem; }
.ling-example .word { display: flex; flex-direction: column; }
.ling-example .word .gloss { font-size: 0.88em; }
.ling-example .form { font-style: italic; }
.ling-example .context, .ling-example .reading { font-size: 0.92em; }
"##]
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      match data.getStr? >>= Json.parse >>= FromJson.fromJson? (α := Array PrintedExample) with
      | .error e => reportError s!"Malformed examples: {e}"; return .empty
      | .ok xs =>
        let row (x : PrintedExample) : Output.Html := html%{
          <div class="ling-example">
            <span class="number">{x.number}</span>
            <span class="mark">{x.mark}</span>
            <div>
              {if x.context.isEmpty then .empty else
                html%{<div class="context">{s!"Context: {x.context}"}</div>} }
              {if x.words.isEmpty then html%{<div class="form">{x.text}</div>} else
                html%{<div class="words">{x.words.map fun (w, g) ↦
                  html%{<span class="word"><span class="form">{w}</span><span class="gloss">{g}</span></span>} }</div>} }
              {if x.translation.isEmpty then .empty else
                html%{<div class="translation">{s!"‘{x.translation}’"}</div>} }
              {x.readings.map fun (r, ok) ↦
                html%{<div class="reading">{r ++ if ok then ": available" else ": not available"}</div>} }
            </div>
          </div> }
        return html%{<div class="ling-examples">{xs.map row}</div>}

/-- The arguments of `{examples}`. -/
structure ExamplesConfig where
  /-- The study, by the name of its data file. -/
  study : Ident
  /-- The identifiers of the examples, such as `ex16`, separated by commas. -/
  ids : String
  /-- Whether to print the gloss line. -/
  gloss : Bool
  /-- Whether to print the readings. -/
  readings : Bool

meta instance : FromArgs ExamplesConfig DocElabM where
  fromArgs := ExamplesConfig.mk <$> .positional `study .ident <*> .positional `ids .string <*>
    .namedD `gloss .bool true <*> .namedD `readings .bool false

/-- Prints examples of a study from its data file. -/
@[block_command]
meta def examples : BlockCommandOf ExamplesConfig
  | { study, ids, gloss, readings } => do
    let name := study.getId.toString
    -- Lake elaborates from the directory of this package, an editor from there or from the root.
    let rel : System.FilePath := "Linglib" / "Data" / "Examples" / s!"{name}.json"
    let some path ← [".." / rel, rel].findM? (·.pathExists)
      | throwErrorAt study "No example data for {name}"
    let file ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
    -- Some files are the array of examples, others an object that holds it.
    let all ← IO.ofExcept <| file.getArr? <|> file.getObjValAs? (Array Json) "examples"
    let xs ← (ids.splitOn ",").toArray.mapM fun i ↦ do
      let id := s!"{name.toLower}_{i.trimAscii}"
      let some j := all.find? fun j ↦ (j.getObjValAs? String "id").toOption == some id
        | throwError "{path} has no example {id}"
      IO.ofExcept <| readExample gloss readings j
    ``(Verso.Doc.Block.other (Block.examples $(quote (Json.arr xs).compress)) #[])

end StudyPages
