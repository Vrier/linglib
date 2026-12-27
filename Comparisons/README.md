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

Nothing outside this directory imports a file of it. A comparison may have a second file, as
`BathroomAlternatives.lean` is one for `BathroomDisjunction.lean`.

## The explorer

`Explorer.lean` puts the comparisons in one form and computes the data of a page that sets out
each theory's truth conditions, its predictions and the reported judgments, and on which a reader accepts
judgments, adds assumptions and sees which theories still fit.
`python3 scripts/gen_explorer_page.py` writes the page. A new comparison is shown there once it has an
`Exhibit`: its cases, its theories, its `predict`, the theorem that derives `predict` from the models,
its judgments as conditions on outcomes, each with the theorem that it comes from, what else is proved,
and what is not covered.

`Counterfactuals.lean` compares assumptions instead of theories: it settles which inferences with
counterfactuals each choice of assumptions about similarity makes valid.
`CounterfactualsExplorer.lean` computes the data of its page, and
`python3 scripts/gen_counterfactuals_page.py` writes it.
