module

public import Linglib.Data.Statistics.Schema

/-!
# TieuKrizChemla2019: statistics (generated)

Auto-generated from `Linglib/Data/Statistics/TieuKrizChemla2019.json` by
`scripts/gen_statistics.py`. Do not edit by hand: edit the JSON and re-run the generator.

How adults responded to a plural definite, 'The hearts are red' and 'The hearts are not red' in
French, where two of four objects had the color. A participant is sorted by the responses to three
positive and three negative targets. Only the adult counts are recorded, not the children's. They
are the counts given in the text of the results sections. In Experiment 1 Table 1 also prints the
counts split by scalar implicature, and as read here its homogeneous cells sum to 15 and not 16, so
the table should be compared with the paper. All adults passed the controls, which include definites
where all or none of the objects have the color.

## References

* [tieu-kriz-chemla-2019]
-/

@[expose] public section

namespace TieuKrizChemla2019

open Data.Statistics

/-- The experiment. -/
inductive Experiment where
  /-- 1: A binary truth-value judgment. -/
  | one
  /-- 2: A choice between a minimal, an intermediate and a maximal reward. -/
  | two
  deriving DecidableEq, Repr, Fintype

/-- How a participant treats the definite where some and not all of the objects have the color. -/
inductive Pattern where
  /-- homogeneous: does not accept the positive sentence as true, and does not accept the
  negative one as true -/
  | homogeneous
  /-- existential: accepts the positive sentence and not the negative one -/
  | existential
  /-- universal: accepts the negative sentence and not the positive one -/
  | universal
  deriving DecidableEq, Repr, Fintype

/-- A row of §4.2.1, §5.2.3: how many adults showed each pattern, out of 22 in Experiment 1 and
25 in Experiment 2. -/
structure AdultPattern where
  /-- The experiment. -/
  experiment : Experiment
  /-- The pattern. -/
  pattern : Pattern
  /-- The adults who showed it. -/
  adults : ℕ
  deriving DecidableEq, Repr

/-- The 6 rows of §4.2.1, §5.2.3, in the paper's order; from an experiment; not yet checked
against the source. -/
def adultPatterns : List AdultPattern :=
  [⟨.one, .homogeneous, 16⟩,
   ⟨.one, .existential, 0⟩,
   ⟨.one, .universal, 6⟩,
   ⟨.two, .homogeneous, 23⟩,
   ⟨.two, .existential, 0⟩,
   ⟨.two, .universal, 2⟩]

end TieuKrizChemla2019
