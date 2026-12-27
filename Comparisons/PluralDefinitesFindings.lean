module

public import Comparisons.PluralDefinites
public import Linglib.Data.Examples.GuerriniWehbe2025
public import Linglib.Data.Statistics.TieuKrizChemla2019
public import Linglib.Semantics.Outcome.Suite

/-!
# Judgments about plural definites

The reported judgments about *the kids laughed* and *the kids didn't laugh*, each as a test that a
theory can be run against, with theorems that read their evidence from the library's data. The tests
name no theory. How firmly each judgment is established is recorded with its sources in
`standing/plural-definites.toml`.

All are judgments out of the blue, where no context makes some of the kids negligible.

## TODO

* Judgments where a context makes exceptions negligible, for which a theory has to be run with an
  issue.
* The definite under *all*, *no* and *exactly two*, on which Križ and Chemla have results.

## References

* [bar-lev-2021]
* [guerrini-wehbe-2025]
* [kriz-chemla-2015]
* [tieu-kriz-chemla-2019]
-/

@[expose] public section

namespace PluralDefinites

/-- The sentences judged. -/
inductive Sentence where
  /-- *The kids laughed*. -/
  | positive
  /-- *The kids didn't laugh*. -/
  | negated
  deriving DecidableEq, Repr, Fintype

/-- The logical forms of a sentence. -/
def Sentence.forms : Sentence → List Form
  | positive => [.plain]
  | negated => [.negPlural, .pluralNeg]

/-- The reported judgments. Two may be about one sentence in one scenario, where sources report
different things or one says more than another. -/
inductive Finding where
  /-- *The kids laughed* is true if all of them did. -/
  | positiveAll
  /-- *The kids laughed* is false if none of them did. -/
  | positiveNone
  /-- *The kids laughed* is not true if only some of them did. -/
  | positiveMixedNotTrue
  /-- *The kids laughed* is neither true nor false if only some of them did. -/
  | positiveMixedNeither
  /-- *The kids didn't laugh* is false if all of them did. -/
  | negatedAll
  /-- *The kids didn't laugh* is true if none of them did. -/
  | negatedNone
  /-- *The kids didn't laugh* is not true if only some of them laughed. -/
  | negatedMixedNotTrue
  /-- *The kids didn't laugh* is neither true nor false if only some of them laughed. -/
  | negatedMixedNeither
  /-- *The kids laughed* presupposes that all or none of them did. -/
  | positivePresupposes
  /-- *The kids didn't laugh* presupposes that all or none of them did. -/
  | negatedPresupposes
  deriving DecidableEq, Repr, Fintype

/-- The test for each judgment. -/
def Finding.test : Finding → JudgmentTest Sentence Scenario
  | positiveAll => ⟨.positive, .all, .responds [.true]⟩
  | positiveNone => ⟨.positive, .none, .responds [.false]⟩
  | positiveMixedNotTrue => ⟨.positive, .mixed, .responds [.false, .neither]⟩
  | positiveMixedNeither => ⟨.positive, .mixed, .responds [.neither]⟩
  | negatedAll => ⟨.negated, .all, .responds [.false]⟩
  | negatedNone => ⟨.negated, .none, .responds [.true]⟩
  | negatedMixedNotTrue => ⟨.negated, .mixed, .responds [.false, .neither]⟩
  | negatedMixedNeither => ⟨.negated, .mixed, .responds [.neither]⟩
  | positivePresupposes => ⟨.positive, .mixed, .presuppositionFails⟩
  | negatedPresupposes => ⟨.negated, .mixed, .presuppositionFails⟩

/-! ### The evidence in the library's data -/

section Evidence

open KrizChemla2015 (gapTests)
open TieuKrizChemla2019 (adultPatterns)
open BarLev2021.Examples

/-- Križ and Chemla tested the positive sentence in the mixed scenario in seven experiments and
found a gap in each. -/
theorem gapTests_positive :
    (gapTests.filter (·.embedding = .unembedded)).map (·.found) = List.replicate 7 .yes := by
  decide

/-- They tested the negated sentence in two, and found a gap in both. -/
theorem gapTests_negated :
    (gapTests.filter (·.embedding = .negation)).map (·.found) = List.replicate 2 .yes := by
  decide

/-- No adult in either experiment of Tieu, Križ and Chemla showed the pattern of accepting the
positive sentence in the mixed scenario. -/
theorem adultPatterns_positive :
    ∀ r ∈ adultPatterns, r.pattern = .existential → r.adults = 0 := by
  decide

/-- Most adults did not accept the negated sentence there, but in each experiment some did: 6 of 22
and 2 of 25. -/
theorem adultPatterns_negated :
    (adultPatterns.filter (·.pattern = .homogeneous)).map (·.adults) = [16, 23] ∧
      (adultPatterns.filter (·.pattern = .universal)).map (·.adults) = [6, 2] := by
  decide

/-- Bar-Lev reports a plural definite as true if all, false if none, and neither if only some. -/
theorem barLev_positive :
    ex_73.readings.map Prod.snd = [.acceptable, .acceptable, .acceptable] ∧
      ex_73.readings.map Prod.fst = ["true if Mary read all of the books",
        "false if Mary read none", "neither true nor false if some but not all"] := by
  decide

/-- He reports the negated sentence as conveying that none did, and not merely that not all did. -/
theorem barLev_negated :
    ex_1b.readings.lookup "none of the kids laughed" = some .acceptable ∧
      ex_1b.readings.lookup "not all the kids laughed" = some .unacceptable := by
  decide

/-- He marks *neither true nor false* as questionable for the negated sentence in the mixed
scenario, where Križ and Chemla found a gap. -/
theorem barLev_negated_mixed :
    ex_82b.readings.lookup "neither true nor false if some but not all of the squares are red" =
      some .questionable := by
  decide

/-- Guerrini and Wehbe report a plural definite as odd where it is known that at least some, or that
not all, of the plurality have the property. They conclude that it has nothing to add there, since
it presupposes that all or none do. -/
theorem guerriniWehbe_odd :
    GuerriniWehbe2025.Examples.ex_10a.judgment = .unacceptable ∧
      GuerriniWehbe2025.Examples.ex_10b.judgment = .unacceptable ∧
        GuerriniWehbe2025.Examples.ex_23.judgment = .unacceptable := by
  decide

end Evidence

end PluralDefinites
