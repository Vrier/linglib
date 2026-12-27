# `Comparisons/`: one phenomenon per file

A file here runs the models of several studies on the same cases and proves where their
predictions agree and where they part. It is named for the phenomenon.

This directory is provisional. `Studies/` holds one paper per file, so a comparison of several papers
has no place there, and whether it belongs here is an open question.

## What a comparison contains

- **Scenarios.** The cases the theories are run on, stated without reference to any theory, with a
  proof that every situation is in one of them.
- **Predictions.** Each analysis is mapped to an `Outcome` (`Linglib/Semantics/Outcome.lean`) from
  the model of its study. The maps are in `Outcomes/`, under a namespace named for the study, and not
  in the study, since they can add assumptions that the paper does not make. The table of predictions is proved
  equal to what those maps yield. It is never only written down.
- **Separations.** Theorems that say which scenarios separate which theories.
- **Judgments.** The reported judgments that bear on a separating scenario, read from
  `Linglib/Data/Examples/`. A mismatch counts against a theory together with auxiliary assumptions,
  and the file says what those are.
- **Experimental results.** Printed test results, read from `Linglib/Data/Statistics/`. The link from
  outcomes to what participants did is an assumption of its own. It is an explicit argument of the
  theorems, so that another link can be put in its place.
- **Interactions.** A list of further assumptions that could be added to the theories, such as a way of
  strengthening the sentence, given as an `Interaction`
  (`Linglib/Semantics/Outcome/Interaction.lean`). `python3 scripts/gen_interactions.py` searches the
  combinations and writes what it finds to `reports/`: which assumptions change nothing, which turn
  one theory into another, and which decide whether a theory fits the experiment. A finding worth
  keeping is then proved of the models, since the search only reads the table.

- **Tests.** The reported judgments as tests that any theory can be run against, sorted into standard,
  supported, contested and claimed ones. See below.

## Testing a theory against the judgments

`PluralDefinitesFindings.lean` states the reported judgments about plural definites as tests, without
reference to any theory. Their tiers and evidence are in `standing/plural-definites.toml`
(`standing/README.md` has the criteria). `PluralDefinitesTests.lean` runs the theories against them,
and `reports/PluralDefinitesTests.md` has the results.

To test another theory, write its outcomes as a function `Form → Scenario → Outcome`, prove it from
the theory's model, and state which judgments it passes, as is done there for `classical`:

```lean
example : ∀ j : Finding, j.tier ∈ [.standard, .supported] →
    ∀ f ∈ j.test.sentence.forms, j.Passes myTheory f := by decide
```

Failing a standard or supported judgment counts against the theory together with its auxiliary assumptions: the
logical forms given to the sentence, and the link from outcomes to what speakers answer. A contested
judgment says which side the theory takes. To add a phenomenon, write its findings and tests on the
same pattern, with a file in `standing/`.

Nothing outside this directory imports a file of it. A comparison may have a second file, as
`BathroomAlternatives.lean` is one for `BathroomDisjunction.lean`.
