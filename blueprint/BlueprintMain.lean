import VersoManual
import VersoBlueprint.PreviewManifest
import StudyPages.Book

open Verso Doc
open Verso.Genre Manual

-- The Lean statements are printed here, with the notation of the namespaces open here.
open scoped ModalLogic KratzerShimoyama2002

/-- Lets a wide formula scroll on a narrow screen instead of widening the page. -/
def narrowScreens : Verso.Output.Html := .element "style" #[] <| .raw
  "main .katex-display { overflow-x: auto; overflow-y: hidden; }"

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc StudyPages.Book)
    args
    (extensionImpls := by exact extension_impls%)
    (config := { extraHead := #[narrowScreens] })
