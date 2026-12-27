module

public import Comparisons.PluralDefinitesFindings
public import Comparisons.PluralDefinitesTiers

/-!
# Five theories of plural definites against the reported judgments

The theories compared in `Comparisons/PluralDefinites.lean`, run against the judgments of
`Comparisons/PluralDefinitesFindings.lean`, tier by tier. The table is in
`Comparisons/reports/PluralDefinitesTests.md`.

* All five pass every standard and every supported judgment (`passes_standard`, `passes_supported`), so
  these do not decide between them.
* They divide on one contested judgment, whether the negated sentence is neither true nor false where
  only some of the kids laughed (`negatedMixedNeither_iff`), and there only if negation scopes above
  the plural.
* The claimed judgments, that the sentences carry a presupposition, are predicted by Guerrini and
  Wehbe alone (`presupposes_iff`).

The supported judgments still rule something out. The textbook meanings, *all* for the positive sentence
and its classical negation for the other, fail one of them (`classical_not_passes_iff`).

The theorems are stated of the tiers as `standing/plural-definites.toml` has them. A judgment moved to
another tier makes those that no longer hold fail to compile.

## Running another theory

Write its outcomes as a function `Form → Scenario → Outcome` and ask for the verdicts, as
`classical` does below. The outcomes of a theory with a model should be proved from it, as
`Theory.outcome_eq_predict` does for the five.
-/

@[expose] public section

namespace PluralDefinites

open Theory Finding

/-- A theory, given by its outcomes, passes the test for a judgment on a logical form. -/
abbrev Finding.Passes (j : Finding) (predict : Form → Scenario → Outcome) (f : Form) : Prop :=
  j.test.Passes Outcome.response predict f

/-- Every theory passes every standard judgment, on every logical form of the sentence. -/
theorem passes_standard (t : Theory) :
    ∀ j : Finding, j.tier = .standard → ∀ f ∈ j.test.sentence.forms, j.Passes t.predict f := by
  revert t
  decide

/-- Every theory passes every supported judgment, on every logical form of the sentence. -/
theorem passes_supported (t : Theory) :
    ∀ j : Finding, j.tier = .supported → ∀ f ∈ j.test.sentence.forms, j.Passes t.predict f := by
  revert t
  decide

/-- Every theory has the negated sentence not true where only some of the kids laughed. -/
theorem passes_negatedMixedNotTrue (t : Theory) :
    ∀ f ∈ Sentence.negated.forms, negatedMixedNotTrue.Passes t.predict f := by
  revert t
  decide

/-- With negation above the plural, the implicature theories do not have the negated sentence
neither true nor false where only some of the kids laughed. With the plural above negation every
theory does. -/
theorem negatedMixedNeither_iff (t : Theory) :
    (negatedMixedNeither.Passes t.predict .negPlural ↔ t ∉ [magri, barLev]) ∧
      negatedMixedNeither.Passes t.predict .pluralNeg := by
  revert t
  decide

/-- Only Guerrini and Wehbe's theory predicts a claimed judgment, and it predicts them all. -/
theorem presupposes_iff (t : Theory) :
    ∀ j : Finding, j.tier = .claimed → ∀ f ∈ j.test.sentence.forms,
      (j.Passes t.predict f ↔ t = guerriniWehbe) := by
  revert t
  decide

/-! ### A theory from outside the comparison -/

/-- The textbook meanings: the positive sentence says that all the kids laughed, and the negated one
is its classical negation, or says of each kid that they didn't laugh. -/
def classical : Form → Scenario → Outcome
  | .plain, .all | .negPlural, .none | .negPlural, .mixed | .pluralNeg, .none => .true
  | _, _ => .false

/-- The textbook meanings pass every standard judgment. -/
theorem classical_passes_standard :
    ∀ j : Finding, j.tier = .standard → ∀ f ∈ j.test.sentence.forms, j.Passes classical f := by
  decide

/-- The one supported judgment that the textbook meanings fail is that the positive sentence is
neither true nor false where only some of the kids laughed. -/
theorem classical_not_passes_iff :
    ∀ j : Finding, j.tier = .supported →
      ((∃ f ∈ j.test.sentence.forms, ¬ j.Passes classical f) ↔ j = positiveMixedNeither) := by
  decide

/-! ### The suite -/

/-- The judgments, their tiers and the five theories. -/
def suite : JudgmentSuite Theory Finding Sentence Form Scenario where
  theories := [(kriz, "Križ"), (krizSpector, "Križ and Spector"), (magri, "Magri"),
    (barLev, "Bar-Lev"), (guerriniWehbe, "Guerrini and Wehbe")]
  judgments := [
    (positiveAll, "*the kids laughed* is true if all did"),
    (positiveNone, "*the kids laughed* is false if none did"),
    (positiveMixedNotTrue, "*the kids laughed* is not true if only some did"),
    (positiveMixedNeither, "*the kids laughed* is neither true nor false if only some did"),
    (negatedAll, "*the kids didn't laugh* is false if all did"),
    (negatedNone, "*the kids didn't laugh* is true if none did"),
    (negatedMixedNotTrue, "*the kids didn't laugh* is not true if only some did"),
    (negatedMixedNeither, "*the kids didn't laugh* is neither true nor false if only some did"),
    (positivePresupposes, "*the kids laughed* presupposes that all or none did"),
    (negatedPresupposes, "*the kids didn't laugh* presupposes that all or none did")]
  tier := Finding.tier
  test := Finding.test
  forms := Sentence.forms
  describeForm
    | .plain => "there is no negation"
    | .negPlural => "negation scopes above the plural"
    | .pluralNeg => "the plural scopes above negation"
  predict := Theory.predict

/-- The suite lists every judgment. -/
theorem mem_suite (j : Finding) : j ∈ suite.judgments.map Prod.fst := by
  revert j
  decide

end PluralDefinites
