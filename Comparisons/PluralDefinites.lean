module

public import Linglib.Data.Examples.BarLev2021
public import Studies.BarLev2021
public import Studies.GuerriniWehbe2025
public import Studies.Kriz2016
public import Studies.KrizChemla2015
public import Studies.KrizSpector2021
public import Studies.Magri2014

/-!
# Five theories of plural definites

*The kids laughed* conveys that all of them did, and *the kids didn't laugh* that none did. Five
studies say why, and differ in what they say of either sentence where only some of the kids laughed.
Each study maps its own analysis to an `Outcome` at a world, and this file runs the five on the same
scenarios. There are three: all, some but not all, or none of the plurality has the property, and
every world is in exactly one. All five agree on the first and the last. Where only some of the
plurality has the property, they say the following.

| Logical form | Križ | Križ and Spector | Magri | Bar-Lev | Guerrini and Wehbe |
|---|---|---|---|---|---|
| *the kids laughed* | gap | gap | gap | gap | failure |
| *the kids didn't laugh*, negation above the plural | gap | gap | false | false | failure |
| *the kids didn't laugh*, the plural above negation | gap | gap | gap | gap | failure |

A *failure* here is a presupposition failure that leaves the sentence neither true nor false.

The table is `Theory.predict`, and `Theory.outcome_eq_predict` derives it from the models of the
studies, for any plurality of at least two and any worlds that keep its members apart. The positive
sentence therefore separates only the presuppositional theory from the rest. The negated sentence
separates the implicature theories from the others, but only while negation scopes above the plural.

## The judgments that decide

* Križ and Chemla found a gap for *the triangles are not green* in both experiments that tested it.
  That is against the implicature theories on the narrow-scope logical form, and against no theory
  on the wide-scope one (`negation_iff`).
* Bar-Lev reports the same gap judgment as clear for *the squares are red* and as questionable for
  *the squares aren't red*. Only a theory that treats the two sentences differently on the
  narrow-scope form leads one to expect a contrast (`squares_iff`).
* A non-maximal reading of the negated sentence, on which it is true although some of the kids
  laughed, exists on Križ's and on Križ and Spector's theory under a suitable issue. On the
  narrow-scope form no choice of alternatives yields one for Bar-Lev or for Guerrini and Wehbe
  (`nonMaximal_negation`). Bar-Lev reports that many speakers accept such a reading and some reject
  it, and notes that the plural may scope above negation there.

## Implementation notes

What counts as false is an assumption about the implicature theories, whose sentences have two
meanings, a literal and a strengthened one. Here a sentence is verified where its strengthened
meaning is true and falsified where its literal meaning is false, the construal that
[kriz-chemla-2015] assess. On another, a sentence is falsified where its negation is true once
strengthened, which is how the gap is stated in the study of Magri (`Magri2014.primal_gap`). On that
construal the implicature theories have a gap for the negated sentence too, and Križ and Chemla's
result no longer tells against them (`outcomeByNegation_mixed`). They then have the table of Križ's
theory throughout (`outcomeByNegation_eq_predict`).

The experiments ask whether a sentence is completely true, completely false or neither, and do not
tell a `gap` from a `failure`. Whether homogeneity is a presupposition has to be decided by
judgments that this file does not cover, such as those on how it projects.

Guerrini and Wehbe's outcomes are those with no alternative pruned, and with the presupposition of
the negated sentence not accommodated below negation.

## TODO

* Other embeddings, *all*, *no* and *exactly two*, on which Križ and Chemla have results.
* The dependence of the positive sentence on the issue.

## References

* [bar-lev-2021]
* [guerrini-wehbe-2025]
* [kriz-2016]
* [kriz-chemla-2015]
* [kriz-spector-2021]
* [magri-2014]
-/

@[expose] public section

namespace PluralDefinites

open Bilattice Exhaustification
open BarLev2021 (atom)

attribute [local simp] Outcome.ofProp Outcome.ofProps Outcome.true Outcome.false Outcome.gap
  Outcome.failure FOUR.T FOUR.F FOUR.U

variable {Atom W : Type*} {x : Finset Atom} {P : Atom → W → Prop} {w : W}

/-! ### The scenarios -/

/-- The scenarios for a plural predication, by how much of the plurality has the property. -/
inductive Scenario where
  /-- Every member has the property. -/
  | all
  /-- Some members have the property and some do not. -/
  | mixed
  /-- No member has the property. -/
  | none
  deriving DecidableEq, Repr, Fintype

/-- The scenario holds of the plurality `x` where `p` are the things with the property. -/
def Scenario.Holds (x : Finset Atom) (p : Atom → Prop) : Scenario → Prop
  | all => ∀ a ∈ x, p a
  | mixed => (∃ a ∈ x, p a) ∧ ∃ a ∈ x, ¬ p a
  | none => ∀ a ∈ x, ¬ p a

/-- Every property is in exactly one scenario. -/
theorem existsUnique_holds (hx : x.Nonempty) (p : Atom → Prop) :
    ∃! s : Scenario, s.Holds x p := by
  obtain ⟨a, ha⟩ := hx
  by_cases h₁ : ∀ a ∈ x, p a
  · refine ⟨.all, h₁, fun s hs ↦ ?_⟩
    cases s
    exacts [rfl, absurd h₁ (by simpa using hs.2), absurd (h₁ a ha) (hs a ha)]
  · by_cases h₂ : ∀ a ∈ x, ¬ p a
    · refine ⟨.none, h₂, fun s hs ↦ ?_⟩
      cases s
      exacts [absurd hs h₁, absurd h₂ (by simpa using hs.1), rfl]
    · refine ⟨.mixed, ⟨by simpa using h₂, by simpa using h₁⟩, fun s hs ↦ ?_⟩
      cases s
      exacts [absurd hs h₁, rfl, absurd hs h₂]

/-! ### The sentences -/

/-- The logical forms compared. The last two are both forms of the negated sentence. -/
inductive Form where
  /-- *The kids laughed*. -/
  | plain
  /-- *The kids didn't laugh*, with negation above the plural. -/
  | negPlural
  /-- *The kids didn't laugh*, with the plural above negation. -/
  | pluralNeg
  deriving DecidableEq, Repr, Fintype

/-! ### The predictions -/

/-- The theories compared. -/
inductive Theory where
  /-- Trivalent plural predication. -/
  | kriz
  /-- Truth on every candidate interpretation. -/
  | krizSpector
  /-- An implicature by double strengthening. -/
  | magri
  /-- An implicature by exhaustification with innocent inclusion. -/
  | barLev
  /-- A presupposition by presuppositional exhaustification. -/
  | guerriniWehbe
  deriving DecidableEq, Repr, Fintype

namespace Theory

section Outcome

open Classical in
/-- The outcome of the positive sentence at a world by a theory, computed in the model of its
study. -/
noncomputable def plain (x : Finset Atom) (P : Atom → W → Prop) (w : W) : Theory → Outcome
  | kriz => Kriz2016.pluralOutcome x P w
  | krizSpector => KrizSpector2021.pluralOutcome x P w
  | magri => Magri2014.pluralOutcome x P w
  | barLev => BarLev2021.pluralOutcome x P w
  | guerriniWehbe => GuerriniWehbe2025.pluralOutcome x P w

open Classical in
/-- The outcome of a logical form at a world by a theory. The plural above negation is the positive
sentence with the negated predicate. -/
noncomputable def outcome (x : Finset Atom) (P : Atom → W → Prop) (w : W) (t : Theory) :
    Form → Outcome
  | .plain => t.plain x P w
  | .pluralNeg => t.plain x (fun a w ↦ ¬ P a w) w
  | .negPlural => match t with
    | kriz => Kriz2016.notPluralOutcome x P w
    | krizSpector => KrizSpector2021.notPluralOutcome x P w
    | magri => Magri2014.notPluralOutcome x P w
    | barLev => BarLev2021.notPluralOutcome x P w
    | guerriniWehbe => GuerriniWehbe2025.notPluralOutcome x P w

end Outcome

/-- The outcome that a theory predicts for a logical form in a scenario. That this is what the
models yield is `outcome_eq_predict`. -/
def predict : Theory → Form → Scenario → Outcome
  | _, .plain, .all | _, .negPlural, .none | _, .pluralNeg, .none => .true
  | _, .plain, .none | _, .negPlural, .all | _, .pluralNeg, .all => .false
  | guerriniWehbe, _, .mixed => .failure FOUR.U
  | magri, .negPlural, .mixed | barLev, .negPlural, .mixed => .false
  | _, _, .mixed => .gap

/-- The worlds keep the members of the plurality apart: each may be the only one with the property,
or the only one without it, and all or none may have it. The implicature theories need this for
their alternatives to be distinct and jointly consistent. -/
structure Independent (x : Finset Atom) (P : Atom → W → Prop) : Prop where
  /-- The property separates the members. -/
  pos : Separating x (atom P)
  /-- So does its negation. -/
  neg : Separating x (atom fun a w ↦ ¬ P a w)

theorem plain_eq (hP : Separating x (atom P)) (hx : 1 < x.card) (w : W) (t : Theory) :
    t.plain x P w = .ofProps (t = guerriniWehbe → (∀ a ∈ x, P a w) ∨ ∀ a ∈ x, ¬ P a w)
      (∀ a ∈ x, P a w) (∀ a ∈ x, ¬ P a w) := by
  classical
  have hne : x.Nonempty := Finset.card_pos.1 (by omega)
  cases t
  · simpa [plain] using Kriz2016.pluralOutcome_eq P w hne
  · simpa [plain] using KrizSpector2021.pluralOutcome_eq P w hne
  · simpa [plain] using Magri2014.pluralOutcome_eq (P := P) w hne hP.all
  · simpa [plain] using BarLev2021.pluralOutcome_eq w hP hne
  · simpa [plain] using GuerriniWehbe2025.pluralOutcome_eq w hP hx

private theorem plain_eq_predict (hP : Separating x (atom P)) (hx : 1 < x.card) {s : Scenario}
    (h : s.Holds x (P · w)) (t : Theory) : t.plain x P w = t.predict .plain s := by
  obtain ⟨a, ha⟩ : x.Nonempty := Finset.card_pos.1 (by omega)
  rw [plain_eq hP hx]
  cases s with
  | all =>
    have h : ∀ a ∈ x, P a w := h
    have hn : ¬ ∀ a ∈ x, ¬ P a w := fun hn ↦ hn a ha (h a ha)
    rw [Outcome.ofProps_eq_true (fun _ ↦ .inl h) h hn]
    cases t <;> rfl
  | none =>
    have h : ∀ a ∈ x, ¬ P a w := h
    have hn : ¬ ∀ a ∈ x, P a w := fun hn ↦ h a ha (hn a ha)
    rw [Outcome.ofProps_eq_false (fun _ ↦ .inr h) hn h]
    cases t <;> rfl
  | mixed =>
    obtain ⟨⟨b, hb, hPb⟩, c, hc, hPc⟩ := h
    have h₁ : ¬ ∀ a ∈ x, P a w := fun h ↦ hPc (h c hc)
    have h₂ : ¬ ∀ a ∈ x, ¬ P a w := fun h ↦ h b hb hPb
    cases t <;> simp only [h₁, h₂] <;> simp [predict]

/-- The outcome by a theory depends only on the scenario that the world is in, and is the one in the
table. -/
theorem outcome_eq_predict (hP : Independent x P) (hx : 1 < x.card) {s : Scenario}
    (h : s.Holds x (P · w)) (t : Theory) (f : Form) : t.outcome x P w f = t.predict f s := by
  classical
  have hne : x.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, ha⟩ := hne
  cases f with
  | plain => exact plain_eq_predict hP.pos hx h t
  | pluralNeg =>
    cases s with
    | all =>
      have h : Scenario.none.Holds x (¬ P · w) := fun a ha ↦ not_not_intro (h a ha)
      exact (plain_eq_predict hP.neg hx h t).trans (by cases t <;> rfl)
    | none =>
      have h : Scenario.all.Holds x (¬ P · w) := h
      exact (plain_eq_predict hP.neg hx h t).trans (by cases t <;> rfl)
    | mixed =>
      have h : Scenario.mixed.Holds x (¬ P · w) := ⟨h.2, h.1.imp fun _ h ↦ h.imp id not_not_intro⟩
      exact (plain_eq_predict hP.neg hx h t).trans (by cases t <;> rfl)
  | negPlural =>
    have key : t.outcome x P w .negPlural = match t with
        | guerriniWehbe => .ofProps ((∀ a ∈ x, P a w) ∨ ∀ a ∈ x, ¬ P a w)
            (∀ a ∈ x, ¬ P a w) (∀ a ∈ x, P a w)
        | magri | barLev => .ofProp (∀ a ∈ x, ¬ P a w)
        | kriz | krizSpector => .ofProps True (∀ a ∈ x, ¬ P a w) (∀ a ∈ x, P a w) := by
      cases t
      · exact Kriz2016.notPluralOutcome_eq P w ⟨a, ha⟩
      · exact KrizSpector2021.notPluralOutcome_eq P w ⟨a, ha⟩
      · exact Magri2014.notPluralOutcome_eq w ⟨a, ha⟩
      · exact BarLev2021.notPluralOutcome_eq w hP.neg.all
      · exact GuerriniWehbe2025.notPluralOutcome_eq w hP.pos hx
    rw [key]
    cases s with
    | all =>
      have h : ∀ a ∈ x, P a w := h
      have hn : ¬ ∀ a ∈ x, ¬ P a w := fun hn ↦ hn a ha (h a ha)
      cases t <;> simp only [eq_true h, hn] <;> simp [predict]
    | none =>
      have h : ∀ a ∈ x, ¬ P a w := h
      have hn : ¬ ∀ a ∈ x, P a w := fun hn ↦ h a ha (hn a ha)
      cases t <;> simp only [eq_true h, hn] <;> simp [predict]
    | mixed =>
      obtain ⟨⟨b, hb, hPb⟩, c, hc, hPc⟩ := h
      have h₁ : ¬ ∀ a ∈ x, P a w := fun h ↦ hPc (h c hc)
      have h₂ : ¬ ∀ a ∈ x, ¬ P a w := fun h ↦ h b hb hPb
      cases t <;> simp only [h₁, h₂] <;> simp [predict]

/-- Where a world records which members have the property, the members are independent. -/
theorem independent_holds [DecidableEq Atom] (x : Finset Atom) :
    Independent x (BarLev2021.holds (Atom := Atom)) where
  pos := BarLev2021.separating_holds x
  neg := .mk (fun i _ ↦ ⟨x.erase i, fun j hj ↦ by simp [atom, hj]⟩) ⟨∅, by simp [atom]⟩

/-! ### Where the theories part -/

/-- Two theories are separated by a logical form in a scenario where they predict different
outcomes. -/
def Separates (f : Form) (s : Scenario) (t t' : Theory) : Prop := t.predict f s ≠ t'.predict f s

instance (f : Form) (s : Scenario) (t t' : Theory) : Decidable (Separates f s t t') :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- Where the plurality is alike, no two theories are separated. -/
theorem not_separates_of_ne_mixed :
    ∀ f, ∀ s ≠ Scenario.mixed, ∀ t t', ¬ Separates f s t t' := by
  decide

/-- The positive sentence, and the negated one with the plural above negation, separate only
Guerrini and Wehbe from the others. -/
theorem separates_mixed_iff : ∀ f ≠ Form.negPlural, ∀ t t',
    Separates f .mixed t t' ↔ t ≠ t' ∧ (t = guerriniWehbe ∨ t' = guerriniWehbe) := by
  decide

/-- With negation above the plural, only the two trivalent theories agree, and the two implicature
theories. -/
theorem not_separates_negPlural_iff : ∀ t t',
    ¬ Separates .negPlural .mixed t t' ↔ t = t' ∨ (t ∈ [kriz, krizSpector] ∧
      t' ∈ [kriz, krizSpector]) ∨ (t ∈ [magri, barLev] ∧ t' ∈ [magri, barLev]) := by
  decide

/-- No logical form in any scenario separates Križ from Križ and Spector, or Magri from Bar-Lev. -/
theorem forall_not_separates_iff : ∀ t t', (∀ f s, ¬ Separates f s t t') ↔
    t = t' ∨ (t ∈ [kriz, krizSpector] ∧ t' ∈ [kriz, krizSpector]) ∨
      (t ∈ [magri, barLev] ∧ t' ∈ [magri, barLev]) := by
  decide

end Theory

/-! ### What counts as false

The implicature theories assign a sentence a strengthened meaning. Whether they have a gap for the
negated sentence depends on whether a sentence is falsified where its literal meaning is false, as
in the table, or only where its negation is true once strengthened. -/

section Falsity

/-- The outcome of a sentence that is falsified where its strengthened negation is true, given the
strengthened meanings of the two. -/
noncomputable def outcomeByNegation (p np : Set W) (w : W) : Outcome :=
  .ofProps True (w ∈ p) (w ∈ np)

/-- On that construal, in the mixed scenario, Magri's and Bar-Lev's theories have a gap for the
negated sentence as well as for the positive one. -/
theorem outcomeByNegation_mixed (hP : Theory.Independent x P)
    (h : Scenario.mixed.Holds x (P · w)) :
    let magri := Magri2014.strengthened Magri2014.primalMates
      (Magri2014.primal (Magri2014.someOf x P) (Magri2014.allOf x P)) .mystery
    let notMagri := Magri2014.strengthened Magri2014.primalMates
      (compl ∘ Magri2014.primal (Magri2014.someOf x P) (Magri2014.allOf x P)) .mystery
    let barLev := exhᴵᴱ⁺ᴵᴵ (supClosure (atom P '' ↑x)) (⋃ a ∈ x, atom P a)
    let notBarLev := exhᴵᴱ⁺ᴵᴵ (compl '' supClosure (atom P '' ↑x)) (⋃ a ∈ x, atom P a)ᶜ
    outcomeByNegation magri notMagri w = .gap ∧ outcomeByNegation notMagri magri w = .gap ∧
      outcomeByNegation barLev notBarLev w = .gap ∧
        outcomeByNegation notBarLev barLev w = .gap := by
  obtain ⟨⟨b, hb, hPb⟩, c, hc, hPc⟩ := h
  have hne : x.Nonempty := ⟨b, hb⟩
  have h₁ : ¬ ∀ a ∈ x, P a w := fun h ↦ hPc (h c hc)
  have hm : w ∉ Magri2014.strengthened Magri2014.primalMates
      (Magri2014.primal (Magri2014.someOf x P) (Magri2014.allOf x P)) .mystery := by
    rw [Magri2014.strengthened_primal_mystery_eq_strong (Magri2014.allOf_subset_someOf hne)
      (show (Magri2014.allOf x P).Nonempty from hP.pos.all)]
    exact h₁
  have hm' : w ∉ Magri2014.strengthened Magri2014.primalMates
      (compl ∘ Magri2014.primal (Magri2014.someOf x P) (Magri2014.allOf x P)) .mystery := by
    rw [Magri2014.strengthened_primal_not_mystery (Magri2014.allOf_subset_someOf hne)]
    exact fun h ↦ h ⟨b, hb, hPb⟩
  have hb₁ : w ∉ exhᴵᴱ⁺ᴵᴵ (supClosure (atom P '' ↑x)) (⋃ a ∈ x, atom P a) := by
    rw [BarLev2021.exhII_eq_universal hP.pos hne]
    exact h₁
  have hb₂ : w ∉ exhᴵᴱ⁺ᴵᴵ (compl '' supClosure (atom P '' ↑x)) (⋃ a ∈ x, atom P a)ᶜ :=
    fun h ↦ h.1 (Set.mem_biUnion hb hPb)
  exact ⟨Outcome.ofProps_eq_gap trivial hm hm', Outcome.ofProps_eq_gap trivial hm' hm,
    Outcome.ofProps_eq_gap trivial hb₁ hb₂, Outcome.ofProps_eq_gap trivial hb₂ hb₁⟩

/-- On that construal, in every scenario, Magri's and Bar-Lev's theories have the outcomes of Križ's
for the positive sentence and for the negated one. -/
theorem outcomeByNegation_eq_predict (hP : Theory.Independent x P) (hne : x.Nonempty) {s : Scenario}
    (h : s.Holds x (P · w)) :
    let magri := Magri2014.strengthened Magri2014.primalMates
      (Magri2014.primal (Magri2014.someOf x P) (Magri2014.allOf x P)) .mystery
    let notMagri := Magri2014.strengthened Magri2014.primalMates
      (compl ∘ Magri2014.primal (Magri2014.someOf x P) (Magri2014.allOf x P)) .mystery
    let barLev := exhᴵᴱ⁺ᴵᴵ (supClosure (atom P '' ↑x)) (⋃ a ∈ x, atom P a)
    let notBarLev := exhᴵᴱ⁺ᴵᴵ (compl '' supClosure (atom P '' ↑x)) (⋃ a ∈ x, atom P a)ᶜ
    outcomeByNegation magri notMagri w = Theory.kriz.predict .plain s ∧
      outcomeByNegation notMagri magri w = Theory.kriz.predict .negPlural s ∧
      outcomeByNegation barLev notBarLev w = Theory.kriz.predict .plain s ∧
        outcomeByNegation notBarLev barLev w = Theory.kriz.predict .negPlural s := by
  obtain ⟨w₀, h₀⟩ := hP.neg.all
  have hsub := Magri2014.allOf_subset_someOf (P := P) hne
  have hm := Magri2014.strengthened_primal_mystery_eq_strong hsub
    (show (Magri2014.allOf x P).Nonempty from hP.pos.all)
  have hm' := Magri2014.strengthened_primal_not_mystery hsub
  have hb := BarLev2021.exhII_eq_universal hP.pos hne
  have hb' : exhᴵᴱ⁺ᴵᴵ (compl '' supClosure (atom P '' ↑x)) (⋃ a ∈ x, atom P a)ᶜ =
      (⋃ a ∈ x, atom P a)ᶜ :=
    exhII_compl_biUnion subset_rfl ⟨w₀, by simpa [atom] using h₀⟩
  have e₁ : w ∈ Magri2014.allOf x P ↔ ∀ a ∈ x, P a w := Iff.rfl
  have e₂ : w ∈ (Magri2014.someOf x P)ᶜ ↔ ∀ a ∈ x, ¬ P a w := by
    simp [Magri2014.someOf]
  have e₃ : w ∈ (⋃ a ∈ x, atom P a)ᶜ ↔ ∀ a ∈ x, ¬ P a w := by simp [atom]
  simp only [outcomeByNegation, hm, hm', hb, hb', e₁, e₂, e₃, Set.mem_ofPred_eq]
  obtain ⟨a, ha⟩ := hne
  cases s with
  | all =>
    have h : ∀ a ∈ x, P a w := h
    have hn : ¬ ∀ a ∈ x, ¬ P a w := fun hn ↦ hn a ha (h a ha)
    simp only [eq_true h, hn]
    simp [Theory.predict]
  | none =>
    have h : ∀ a ∈ x, ¬ P a w := h
    have hn : ¬ ∀ a ∈ x, P a w := fun hn ↦ h a ha (hn a ha)
    simp only [eq_true h, hn]
    simp [Theory.predict]
  | mixed =>
    obtain ⟨⟨b, hb, hPb⟩, c, hc, hPc⟩ := h
    have h₁ : ¬ ∀ a ∈ x, P a w := fun h ↦ hPc (h c hc)
    have h₂ : ¬ ∀ a ∈ x, ¬ P a w := fun h ↦ h b hb hPb
    simp only [h₁, h₂]
    simp [Theory.predict]

end Falsity

/-! ### Non-maximal readings of the negated sentence -/

section NonMaximal

variable [Fintype Atom] [DecidableEq Atom]

open KrizSpector2021 (issue TrueOnRelevant reading readP)

/-- Where the issue is only whether at least `n` of the plurality have the property, and some but
fewer do, the negated sentence is usable on Križ's theory and true on Križ and Spector's. With
negation above the plural it is not true on Bar-Lev's theory, whatever the alternatives, nor on
Guerrini and Wehbe's, however they are pruned. -/
theorem nonMaximal_negation {n : ℕ} (hn : n ≤ Fintype.card Atom) {w : Finset Atom}
    (h₀ : w.Nonempty) (h : w.card < n) :
    Trivalent.Usable (issue n n)
        (fun w ↦ (Plurality.barePlural BarLev2021.holds Finset.univ w)ᶜ) w ∧
      TrueOnRelevant (issue n n) Finset.univ (fun D w ↦ ¬ reading D readP w) w ∧
      (∀ C, w ∉ exhᴵᴱ⁺ᴵᴵ C (⋃ a ∈ Finset.univ, atom BarLev2021.holds a)ᶜ) ∧
      ∀ R, (GuerriniWehbe2025.pexPlural Finset.univ Finset.univ BarLev2021.holds R w)ᶜ ≠ .true := by
  obtain ⟨b, hb⟩ := h₀
  have hpos : 0 < n := by omega
  have huniv : (Finset.univ : Finset Atom).Nonempty := ⟨b, Finset.mem_univ b⟩
  refine ⟨⟨?_, ?_⟩, ?_,
    fun C hC ↦ hC.1 (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ b)) hb), fun R hR ↦ ?_⟩
  · refine Setoid.mem_saturation.2 ⟨∅, ?_, ?_⟩
    · simp [Plurality.barePlural, Trivalent.supervaluation_eq_false_iff, huniv]
    · rw [KrizSpector2021.issue_r]
      simp only [Finset.card_empty]
      omega
  · refine Trivalent.addressesIssue_iff.2 fun v u hvu hv hu ↦ ?_
    rw [Trivalent.compl_eq_true_iff, Plurality.barePlural,
      Trivalent.supervaluation_eq_false_iff] at hv
    rw [Trivalent.compl_eq_false_iff, Plurality.barePlural,
      Trivalent.supervaluation_eq_true_iff] at hu
    have hv₀ : v = ∅ := Finset.eq_empty_of_forall_notMem fun a ↦ hv.2 a (Finset.mem_univ a)
    have hu₁ : u = Finset.univ := Finset.eq_univ_of_forall fun a ↦ hu a (Finset.mem_univ a)
    rw [KrizSpector2021.issue_r, hv₀, hu₁, Finset.card_empty, Finset.card_univ] at hvu
    omega
  · exact (KrizSpector2021.trueOnRelevant_not_reading hpos le_rfl hn w).2 h
  · rw [Trivalent.compl_eq_true_iff, GuerriniWehbe2025.pexPlural_eq_false_iff] at hR
    exact hR b (Finset.mem_univ b) (Finset.mem_univ b) hb

end NonMaximal

/-! ### The deciding judgments -/

section Judgments

open Theory
open KrizChemla2015 (gapTests)

/-- An outcome is neither true nor false. The experiments do not tell a gap from a presupposition
failure. -/
def Neither (o : Outcome) : Prop := o.value = FOUR.U

instance (o : Outcome) : Decidable (Neither o) := inferInstanceAs (Decidable (_ = _))

/-- Every test of the positive sentence found a gap where only some of the symbols have the color,
as every theory predicts. -/
theorem unembedded_all (t : Theory) :
    Neither (t.predict .plain .mixed) ∧
      ∀ g ∈ gapTests, g.embedding = .unembedded → g.found = .yes := by
  revert t
  decide

/-- Every test of the negated sentence found a gap. With negation above the plural, all theories but
the implicature theories predict it, and with the plural above negation all do. -/
theorem negation_iff (t : Theory) :
    (∀ g ∈ gapTests, g.embedding = .negation → g.found = .yes) ∧
      (Neither (t.predict .negPlural .mixed) ↔ t ∉ [magri, barLev]) ∧
        Neither (t.predict .pluralNeg .mixed) := by
  revert t
  decide

/-- A display of the unembedded sentence is in the mixed scenario exactly where the experiments
count it as a gap item. -/
theorem holds_mixed_iff_gap (i : KrizChemla2015.Item) (hi : i ∈ KrizChemla2015.items)
    (he : i.embedding = .unembedded) (w : Finset BarLev2021.Symbol) (hw : i.cells = [w.card]) :
    Scenario.mixed.Holds Finset.univ (· ∈ w) ↔ i.condition = .gap := by
  rw [← BarLev2021.gappy_iff_krizChemla_gap.1 i hi he w hw,
    BarLev2021.gappy_iff (BarLev2021.separating_holds _) ⟨0, by simp⟩]
  rfl

open BarLev2021.Examples in
/-- *The squares are red* is judged neither true nor false in the mixed scenario, and *the squares
aren't red* only questionably so. With negation above the plural, the theories that predict the
status for the first sentence and not for the second are the implicature theories. -/
theorem squares_iff (t : Theory) :
    (Neither (t.predict .plain .mixed) ↔
        ex_82a.readings.lookup "neither true nor false if some but not all of the squares are red" =
          some .acceptable) ∧
      ((Neither (t.predict .negPlural .mixed) ↔
        ex_82b.readings.lookup "neither true nor false if some but not all of the squares are red" =
          some .acceptable) ↔ t ∈ [magri, barLev]) := by
  revert t
  decide

end Judgments

end PluralDefinites
