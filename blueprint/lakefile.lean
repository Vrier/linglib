import Lake
open Lake DSL

/-! The study pages: a package of its own, so that Verso is not a dependency of linglib.
    See `README.md` in this directory. -/

require linglib from ".."

require VersoBlueprint from git
  "https://github.com/leanprover/verso-blueprint" @ "v4.37.0"

-- Mathlib last, at linglib's pin, so that its dependency versions take precedence.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"

package StudyPages where
  precompileModules := false
  leanOptions := #[
    ⟨`experimental.module, true⟩,
    ⟨`weak.verso.blueprint.project, "Linglib"⟩,
    -- A page that names a declaration linglib no longer has does not build.
    ⟨`weak.verso.blueprint.externalCode.strictResolve, true⟩,
    ⟨`weak.verso.blueprint.policies, "[{\"kind\":\"formalization\",\"sourceOrigin\":\"Linglib\",\"sourceFormat\":\"verso\",\"targetOrigin\":\"Linglib\",\"targetFormat\":\"lean\"}]"⟩
  ]

/-- The example data the pages print, so that a change to it rebuilds them. -/
input_dir exampleData where
  path := "../Linglib/Data/Examples"
  text := true
  filter := .extension <| .mem #["json"]

@[default_target]
lean_lib StudyPages where
  globs := #[.submodules `StudyPages]
  needs := #[exampleData]
