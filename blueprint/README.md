# `blueprint/`: study pages

Pages that present a study in ordinary semantic notation, with the Lean behind each definition and
result. They are written in [Verso](https://github.com/leanprover/verso) with
[Verso Blueprint](https://github.com/leanprover/verso-blueprint).

This is a Lake package of its own, the nested layout Verso Blueprint describes for an existing
project, so Verso is not a dependency of linglib and `lake build` at the root does not build the
pages.

## Building

```bash
cd blueprint
lake exe cache get
lake exe vbp build --serve
```

The site is written to `_out/site/html-multi/`. The first build compiles Verso as well. When linglib
moves to a new Lean version, `lean-toolchain`, the mathlib pin and the Verso Blueprint branch in
`lakefile.lean` move with it, followed by `lake update`.

## Adding a page

1. Write `StudyPages/{AuthorYear}.lean`, with `StudyPages/KratzerShimoyama2002.lean` as a model.
2. Include it in `StudyPages/Book.lean`.
3. Open the namespaces whose notation the Lean statements should be printed with in
   `BlueprintMain.lean`.

On a page:

- `:::definition "label" (lean := "AuthorYear.name")`, and likewise `:::theorem`, ties a statement to
  declarations of the study. A name linglib does not have fails the build, and so does an example or
  definition the commands below cannot find.
- `{examples AuthorYear "ex16, ex17"}` prints glossed examples from `Linglib/Data/Examples/`, with
  their numbers and judgment marks. `(gloss := false)` leaves out the gloss line.
- `{definitions AuthorYear "opExists"}` prints definitions as the study file writes them.

Lean checks the declarations, and that the page refers to ones that exist. It does not check that the
prose and formulas of a page say what the declarations say. That takes a reader.
