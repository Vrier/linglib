# `blueprint/`: study pages

Pages that present formal semantics in ordinary notation, with the Lean behind each definition and
result. An area page gives the definitions shared by the theories of a field, such as
quantification, and the points on which they differ. A topic page sets the theories of one phenomenon
side by side, from `Comparisons/`. A paper page follows one study. Titles and headings are noun
phrases. The pages are written in [Verso](https://github.com/leanprover/verso) with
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

1. For a paper, write `StudyPages/{AuthorYear}.lean`, with `StudyPages/KratzerShimoyama2002.lean` as
   a model. For a topic, write `StudyPages/Topics/{Topic}.lean`, with
   `StudyPages/Topics/FreeChoice.lean` as a model. It needs a comparison with an `Exhibit` in
   `Comparisons/Explorer.lean`. For an area, write `StudyPages/Areas/{Area}.lean`, with
   `StudyPages/Areas/Quantification.lean` as a model. It draws on the library and on several studies,
   and needs no comparison.
2. Include it in `StudyPages/Book.lean`, and add it to the table there.
3. Open the namespaces whose notation the Lean statements should be printed with in
   `BlueprintMain.lean`.

Titles and headings are noun phrases, not questions or sentences.

On a page:

- `:::definition "label" (lean := "AuthorYear.name")`, and likewise `:::theorem`, ties a statement to
  declarations of the study. A name linglib does not have fails the build, and so does an example or
  definition the commands below cannot find.
- `{examples AuthorYear "ex16, ex17"}` prints glossed examples from `Linglib/Data/Examples/`, with
  their numbers and judgment marks. `(gloss := false)` leaves out the gloss line, and
  `(readings := true)` adds the readings.
- `{definitions AuthorYear "opExists"}` prints definitions as the study file writes them, and
  `{definitions Linglib.Semantics.Quantifier.Basic "every, no"}` those of a file of the library.
- `{predictions Explorer.freeChoice}` tabulates what each theory predicts, computed from the
  comparison. `{judgments …}`, `{assumptions …}` and `{uncovered …}` print the comparison's judgments
  with the theories that fit them, what it assumes, and what it leaves out.
- `{references "fox-2007, aloni-2022"}` prints entries of `references.bib`.

Lean checks the declarations, and that the page refers to ones that exist. It does not check that the
prose and formulas of a page say what the declarations say. That takes a reader.
