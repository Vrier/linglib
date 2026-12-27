import VersoManual
import VersoBlueprint.PreviewManifest
import StudyPages.Book

open Verso Doc
open Verso.Genre Manual

-- The Lean statements are printed here, with the notation of the namespaces open here.
open scoped ModalLogic KratzerShimoyama2002

/-- Lets a wide formula or table scroll on a narrow screen instead of widening the page, and sets
results upright, so that italics in them mark example sentences. -/
def pageStyle : Verso.Output.Html := .element "style" #[] <| .raw
  "main .katex-display { overflow-x: auto; overflow-y: hidden; }\
  main table.tabular { display: block; overflow-x: auto; max-width: 100%; }\
  main .bp_wrapper .bp_content.bp_kind_theorem_content { font-style: normal; }"

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc StudyPages.Book)
    args
    (extensionImpls := by exact extension_impls%)
    (config := { extraHead := #[pageStyle] })
