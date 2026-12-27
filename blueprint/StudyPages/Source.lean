module

public import VersoManual

/-!
# Definitions as the source file writes them

Blueprint's own panels print the type of a declaration and not the body of a definition. The block
command `{definitions KratzerShimoyama2002 "opExists, opNeg"}` prints the definitions themselves,
read from `Studies/{AuthorYear}.lean`, without their docstrings. A page about an area names a module
of the library instead, as in `{definitions Linglib.Semantics.Quantifier.Basic "every, no"}`. A name
the file does not declare as a definition is an error.
-/

open Verso Doc Elab ArgParse
open Verso.Genre Manual
open Lean

public section

namespace StudyPages

/-- The source of `def name` or `abbrev name` in the lines of a file: the lines from the declaration
to the next blank line. -/
meta def definitionSource (lines : List String) (name : String) : Option String :=
  let starts (l : String) : Bool :=
    match (l.splitOn " ").dropWhile (["protected", "noncomputable"].contains ·) with
    | "def" :: n :: _ | "abbrev" :: n :: _ => n == name
    | _ => false
  match lines.dropWhile (!starts ·) with
  | [] => none
  | ls => some <| "\n".intercalate <| ls.takeWhile (!·.trimAscii.isEmpty)

block_extension Block.definitions (code : String) where
  data := .str code
  traverse _ _ _ := pure none
  toTeX := none
  extraCss := [r##"
.study-definitions summary { cursor: pointer; font-size: 0.9em; }
.study-definitions pre { white-space: pre-wrap; margin: 0.5rem 0; font-size: 0.85em; line-height: 1.45; }
"##]
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      let .ok code := data.getStr? | reportError "Malformed definitions"; return .empty
      return html%{<details class="study-definitions"><summary>The definition in Lean</summary><pre>{code}</pre></details>}

/-- The arguments of `{definitions}`. -/
structure DefinitionsConfig where
  /-- The study, by the name of its file, or a module of the library. -/
  source : Ident
  /-- The names of the definitions as the file declares them, separated by commas. -/
  names : String

meta instance : FromArgs DefinitionsConfig DocElabM where
  fromArgs := DefinitionsConfig.mk <$> .positional `source .ident <*> .positional `names .string

/-- Prints definitions from the source of a study or of a module of the library. -/
@[block_command]
meta def definitions : BlockCommandOf DefinitionsConfig
  | { source, names } => do
    let module := if source.getId.isAtomic then `Studies ++ source.getId else source.getId
    let rel : System.FilePath := modToFilePath "." module "lean"
    let some path ← [".." / rel, rel].findM? (·.pathExists)
      | throwErrorAt source "No file {rel}"
    let lines := (← IO.FS.readFile path).splitOn "\n"
    let code ← (names.splitOn ",").mapM fun n ↦ do
      let n := n.trimAscii.copy
      let some src := definitionSource lines n
        | throwError "{path} has no definition '{n}'"
      return src
    ``(Verso.Doc.Block.other (Block.definitions $(quote ("\n\n".intercalate code))) #[])

end StudyPages
