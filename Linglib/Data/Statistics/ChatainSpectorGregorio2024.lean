module

public import Linglib.Data.Statistics.Schema

/-!
# ChatainSpectorGregorio2024: statistics (generated)

Auto-generated from `Linglib/Data/Statistics/ChatainSpectorGregorio2024.json` by
`scripts/gen_statistics.py`. Do not edit by hand: edit the JSON and re-run the generator.

Experiment III, a picture rating task on pronouns across conjunction, 'There is a triangle and it is
blue', and across disjunction, 'Either there isn't a triangle or it is blue'. Each picture shows
four colored shapes, and participants rate the sentence on a scale from 1 to 7. The conditions
differ in how many of the shapes are of the kind mentioned and how many of those have the color
mentioned. The mean ratings are only plotted, in Figure 7, and are not recorded. The tests are
likelihood-ratio tests of cumulative link models with participant as random effect. Nearly half of
the participants were excluded, most of them for giving a low rating to the disjunction where no
shape was of the kind mentioned.

## Raw data

* <https://osf.io/edmgx>: preregistration of Experiment III

## References

* [chatain-spector-gregorio-2024]
-/

@[expose] public section

namespace ChatainSpectorGregorio2024

open Data.Statistics

/-- A picture type for the disjunction, (23). -/
inductive DisjCondition where
  /-- Dist-F: exactly one triangle, which is not blue; also printed Disj-False -/
  | oneFalse
  /-- Disj-∃: exactly two triangles, one blue and one not -/
  | existential
  /-- Disj-∀: exactly two triangles, both blue -/
  | universal
  /-- Disj-U: exactly one triangle, which is blue -/
  | unique
  /-- Dist-T1st: no triangle -/
  | firstTrue
  deriving DecidableEq, Repr, Fintype

/-- A picture type for the conjunction, (22). -/
inductive ConjCondition where
  /-- Conj-F1st: no triangle -/
  | firstFalse
  /-- Conj-F2nd: exactly one triangle, which is not blue; also printed Conj-F2 -/
  | secondFalse
  /-- Conj-∃: exactly two triangles, one blue and one not -/
  | existential
  /-- Conj-∀: exactly two triangles, both blue -/
  | universal
  /-- Conj-U: exactly one triangle, which is blue -/
  | unique
  deriving DecidableEq, Repr, Fintype

/-- The participants recruited. (§4.3, p. 23; checked against the page images.) -/
def recruited : ℕ := 130

/-- The participants excluded by either attention check. (§4.3, p. 24; checked against the page
images.) -/
def excluded : ℕ := 61

/-- The excluded participants who failed the second attention check, rating the disjunction below
6 on at least two trials with no shape of the kind mentioned. (§4.3, pp. 23-24; checked
against the page images.) -/
def excludedByDisjunction : ℕ := 59

/-- A row of §4.4, p. 26: the comparisons between conditions in the disjunction block. -/
structure DisjTest where
  /-- The condition rated higher, where the difference is significant. -/
  first : DisjCondition
  /-- The condition it is compared with. -/
  second : DisjCondition
  /-- The likelihood-ratio statistic. -/
  chiSq : Decimal
  /-- Its degrees of freedom. -/
  df : ℕ
  /-- The p-value, corrected by the Holm-Bonferroni method. -/
  p : PValue
  deriving DecidableEq, Repr

/-- The 3 rows of §4.4, p. 26, in the paper's order; from an experiment; checked against the page
images. -/
def disjTests : List DisjTest :=
  [⟨.existential, .oneFalse, ⟨69103, 3⟩, 1, ⟨.lt, ⟨22, 17⟩⟩⟩,  -- printed p ≤ 2.2e-16
   ⟨.universal, .existential, ⟨2998, 2⟩, 1, ⟨.eq, ⟨1746, 10⟩⟩⟩,
   ⟨.universal, .unique, ⟨12348, 4⟩, 1, ⟨.eq, ⟨267, 3⟩⟩⟩]

/-- A row of §4.4, p. 24: the comparisons between conditions in the conjunction block. -/
structure ConjTest where
  /-- The condition rated higher, where the difference is significant. -/
  first : ConjCondition
  /-- The condition it is compared with. -/
  second : ConjCondition
  /-- The likelihood-ratio statistic. -/
  chiSq : Decimal
  /-- Its degrees of freedom. -/
  df : ℕ
  /-- The p-value, corrected by the Holm-Bonferroni method. -/
  p : PValue
  deriving DecidableEq, Repr

/-- The 3 rows of §4.4, p. 24, in the paper's order; from an experiment; checked against the page
images. -/
def conjTests : List ConjTest :=
  [⟨.existential, .secondFalse, ⟨53637, 2⟩, 1, ⟨.lt, ⟨22, 17⟩⟩⟩,  -- printed p ≤ 2.2e-16
   ⟨.existential, .universal, ⟨3841, 4⟩, 1, ⟨.eq, ⟨5354, 4⟩⟩⟩,
   ⟨.unique,  -- the text does not say which is higher; Figure 7 plots Conj-U above Conj-∀
     .universal,
     ⟨47863, 3⟩,
     1,
     ⟨.eq, ⟨2286, 14⟩⟩⟩]

end ChatainSpectorGregorio2024
