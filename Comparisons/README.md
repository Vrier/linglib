# `Comparisons/`: one phenomenon per file

A file here runs the models of several studies on the same cases and proves where their
predictions agree and where they part. It is named for the phenomenon.

This directory is provisional. `Studies/` holds one paper per file, so a comparison of several papers
has no place there, and whether it belongs here is an open question.

## What a comparison contains

- **Scenarios.** The cases the theories are run on, stated without reference to any theory, with a
  proof that every situation is in one of them.
- **Predictions.** Each study maps its own analysis to an `Outcome`
  (`Linglib/Semantics/Outcome.lean`), in the study's own file. The table of predictions is proved
  equal to what those maps yield. It is never only written down.
- **Separations.** Theorems that say which scenarios separate which theories.
- **Judgments.** The reported judgments that bear on a separating scenario, read from
  `Linglib/Data/Examples/`. A mismatch counts against a theory together with auxiliary assumptions,
  and the file says what those are.
- **Experimental results.** Printed test results, read from `Linglib/Data/Statistics/`. The link from
  outcomes to what participants did is an assumption of its own. It is an explicit argument of the
  theorems, so that another link can be put in its place.

Nothing imports a file of this directory.
