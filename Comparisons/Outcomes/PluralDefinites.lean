module

public import Linglib.Semantics.Outcome
public import Studies.BarLev2021
public import Studies.GuerriniWehbe2025
public import Studies.Kriz2016
public import Studies.KrizSpector2021
public import Studies.Magri2014

/-!
# Plural definites: the outcome maps

This file maps five theories of plural definites to an `Outcome`, for
`Comparisons/PluralDefinites.lean`. Each map is computed from the model of a study, is stated in a
namespace named for that study, and comes with a characterization.

Two of the theories are of implicature, and for those the literal meaning settles where a sentence
is falsified. That is our assumption and not a claim of the papers.
-/

@[expose] public section

namespace PluralDefinites

section

open _root_.Kriz2016 Trivalent Plurality

namespace Kriz2016

variable {Atom W : Type*} (x : Finset Atom) (P : Atom → W → Prop) [∀ a w, Decidable (P a w)]
  (w : W)

/-- The outcome of *the `x` are `P`* at a world. The third value is not presuppositional (§4.4), so
it is a gap and not a presupposition failure. -/
noncomputable def pluralOutcome : Outcome :=
  .ofProps True (barePlural P x w = .true) (barePlural P x w = .false)

/-- The outcome of *the `x` are not `P`*, with the plural in the scope of negation. -/
noncomputable def notPluralOutcome : Outcome :=
  .ofProps True ((barePlural P x w)ᶜ = .true) ((barePlural P x w)ᶜ = .false)

variable {x}

theorem pluralOutcome_eq (hx : x.Nonempty) :
    pluralOutcome x P w = .ofProps True (∀ a ∈ x, P a w) (∀ a ∈ x, ¬ P a w) := by
  simp only [pluralOutcome, barePlural, Trivalent.supervaluation_eq_true_iff,
    Trivalent.supervaluation_eq_false_iff, hx, true_and]

theorem notPluralOutcome_eq (hx : x.Nonempty) :
    notPluralOutcome x P w = .ofProps True (∀ a ∈ x, ¬ P a w) (∀ a ∈ x, P a w) := by
  simp only [notPluralOutcome, Trivalent.compl_eq_true_iff, Trivalent.compl_eq_false_iff,
    barePlural, Trivalent.supervaluation_eq_true_iff, Trivalent.supervaluation_eq_false_iff, hx,
    true_and]

end Kriz2016

end

section

open _root_.KrizSpector2021 Plurality

namespace KrizSpector2021

variable {Atom W : Type*}
variable [DecidableEq Atom] (x : Finset Atom) (P : Atom → W → Prop) (w : W)

/-- The outcome of *the `x` are `P`* at a world, for a distributive predicate: verified where every
candidate is true and falsified where every candidate is false, before an issue narrows them
down. -/
noncomputable def pluralOutcome : Outcome :=
  .ofProps True (TrueOnAll x (reading · fun z w ↦ ∀ a ∈ z, P a w) w)
    (FalseOnAll x (reading · fun z w ↦ ∀ a ∈ z, P a w) w)

/-- The outcome of *the `x` are not `P`*, with the plural in the scope of negation. -/
noncomputable def notPluralOutcome : Outcome :=
  .ofProps True (TrueOnAll x (fun D w ↦ ¬ reading D (fun z w ↦ ∀ a ∈ z, P a w) w) w)
    (FalseOnAll x (fun D w ↦ ¬ reading D (fun z w ↦ ∀ a ∈ z, P a w) w) w)

variable {x}

theorem pluralOutcome_eq_kriz [∀ a w, Decidable (P a w)] (hx : x.Nonempty) :
    pluralOutcome x P w = Kriz2016.pluralOutcome x P w := by
  have ht : TrueOnAll x (reading · fun z w ↦ ∀ a ∈ z, P a w) w ↔ barePlural P x w = .true := by
    rw [← value_reading_distributive hx P w]
    unfold value
    split_ifs <;> simp_all
  have hf : FalseOnAll x (reading · fun z w ↦ ∀ a ∈ z, P a w) w ↔ barePlural P x w = .false := by
    rw [falseOnAll_reading hx, barePlural, Trivalent.supervaluation_eq_false_iff]
    refine ⟨fun h ↦ ⟨hx, fun a ha hP ↦ h {a} (mem_parts.2 ⟨Finset.singleton_nonempty a,
      Finset.singleton_subset_iff.2 ha⟩) (by simpa using hP)⟩, fun h z hz hP ↦ ?_⟩
    obtain ⟨a, ha⟩ := (mem_parts.1 hz).1
    exact h.2 a ((mem_parts.1 hz).2 ha) (hP a ha)
  rw [pluralOutcome, Kriz2016.pluralOutcome, ht, hf]

theorem pluralOutcome_eq (hx : x.Nonempty) :
    pluralOutcome x P w = .ofProps True (∀ a ∈ x, P a w) (∀ a ∈ x, ¬ P a w) := by
  classical exact (pluralOutcome_eq_kriz P w hx).trans (Kriz2016.pluralOutcome_eq P w hx)

theorem notPluralOutcome_eq (hx : x.Nonempty) :
    notPluralOutcome x P w = .ofProps True (∀ a ∈ x, ¬ P a w) (∀ a ∈ x, P a w) := by
  have hf : FalseOnAll x (reading · fun z w ↦ ∀ a ∈ z, P a w) w ↔ ∀ a ∈ x, ¬ P a w := by
    rw [falseOnAll_reading hx]
    refine ⟨fun h a ha hP ↦ h {a} (mem_parts.2 ⟨Finset.singleton_nonempty a,
      Finset.singleton_subset_iff.2 ha⟩) (by simpa using hP), fun h z hz hP ↦ ?_⟩
    obtain ⟨a, ha⟩ := (mem_parts.1 hz).1
    exact h a ((mem_parts.1 hz).2 ha) (hP a ha)
  have ht := trueOnAll_reading x (fun z w ↦ ∀ a ∈ z, P a w) w
  rw [notPluralOutcome, ← falseOnAll_iff_trueOnAll_not, hf]
  simp only [FalseOnAll, not_not]
  exact congrArg _ (propext ht)

end KrizSpector2021

end

section

open _root_.Magri2014 Exhaustification Function

namespace Magri2014

variable {W : Type*}
variable {Atom : Type*} (x : Finset Atom) (P : Atom → W → Prop) (w : W)

/-- The proposition that some of the `x` are `P`, the weak pole. -/
def someOf : Set W := {w | ∃ a ∈ x, P a w}

/-- The proposition that all of the `x` are `P`, the strong pole. -/
def allOf : Set W := {w | ∀ a ∈ x, P a w}

/-- The outcome of *the `x` are `P`* at a world: verified where the doubly strengthened sentence is
true, falsified where its plain meaning is already false. -/
noncomputable def pluralOutcome : Outcome :=
  .ofProps True (w ∈ strengthened primalMates (primal (someOf x P) (allOf x P)) .mystery)
    (w ∉ primal (someOf x P) (allOf x P) .mystery)

/-- The outcome of *the `x` are not `P`*, with the plural in the scope of negation. -/
noncomputable def notPluralOutcome : Outcome :=
  .ofProps True (w ∈ strengthened primalMates (compl ∘ primal (someOf x P) (allOf x P)) .mystery)
    (w ∉ (compl ∘ primal (someOf x P) (allOf x P)) .mystery)

variable {x P}

theorem allOf_subset_someOf (hx : x.Nonempty) : allOf x P ⊆ someOf x P :=
  fun _ h ↦ hx.imp fun a ha ↦ ⟨ha, h a ha⟩

theorem pluralOutcome_eq (hx : x.Nonempty) (h : ∃ w, ∀ a ∈ x, P a w) :
    pluralOutcome x P w = .ofProps True (∀ a ∈ x, P a w) (∀ a ∈ x, ¬ P a w) := by
  rw [pluralOutcome, strengthened_primal_mystery_eq_strong (allOf_subset_someOf hx) h]
  simp [primal, someOf, allOf]

theorem notPluralOutcome_eq (hx : x.Nonempty) :
    notPluralOutcome x P w = .ofProp (∀ a ∈ x, ¬ P a w) := by
  rw [notPluralOutcome, strengthened_primal_not_mystery (allOf_subset_someOf hx), Outcome.ofProp]
  simp [primal, someOf]

end Magri2014

end

section

open _root_.BarLev2021 Exhaustification

namespace BarLev2021

variable {Atom W : Type*} {x : Finset Atom} {P : Atom → W → Prop}
variable (x P) (w : W)

/-- The outcome of *the `x` are `P`* at a world: verified where the exhaustified sentence is true,
falsified where the unexhaustified one is already false. In between, the sentence is literally true
and its implicature false. -/
noncomputable def pluralOutcome : Outcome :=
  .ofProps True (w ∈ exhᴵᴱ⁺ᴵᴵ (supClosure (atom P '' ↑x)) (⋃ a ∈ x, atom P a))
    (w ∉ ⋃ a ∈ x, atom P a)

/-- The outcome of *the `x` are not `P`*, with negation over the existential pluralization and the
negated subdomain alternatives. -/
noncomputable def notPluralOutcome : Outcome :=
  .ofProps True (w ∈ exhᴵᴱ⁺ᴵᴵ (compl '' supClosure (atom P '' ↑x)) (⋃ a ∈ x, atom P a)ᶜ)
    (w ∉ (⋃ a ∈ x, atom P a)ᶜ)

variable {x P}

theorem pluralOutcome_eq (h : Separating x (atom P)) (hne : x.Nonempty) :
    pluralOutcome x P w = .ofProps True (∀ a ∈ x, P a w) (∀ a ∈ x, ¬ P a w) := by
  rw [pluralOutcome, exhII_eq_universal h hne]
  simp [atom]

/-- The gap is the paper's gappiness: some question selects a reading true at the world, and
another question one false there. -/
theorem pluralOutcome_eq_gap_iff (h : Separating x (atom P)) (hne : x.Nonempty) :
    pluralOutcome x P w = .gap ↔ Gappy x P w := by
  rw [pluralOutcome_eq w h hne, gappy_iff h hne]
  have : ((∃ a ∈ x, P a w) ∧ ∃ a ∈ x, ¬ P a w) ↔
      (¬ ∀ a ∈ x, ¬ P a w) ∧ ¬ ∀ a ∈ x, P a w := by
    push Not
    rfl
  rw [this]
  generalize (∀ a ∈ x, P a w) = p, (∀ a ∈ x, ¬ P a w) = q
  by_cases p <;> by_cases q <;> simp only [Outcome.ofProps, decide_true, decide_false, *] <;> decide

theorem notPluralOutcome_eq (hn : ∃ w, ∀ a ∈ x, ¬ P a w) :
    notPluralOutcome x P w = .ofProp (∀ a ∈ x, ¬ P a w) := by
  obtain ⟨w₀, h₀⟩ := hn
  rw [notPluralOutcome, exhII_compl_biUnion subset_rfl ⟨w₀, by simpa [atom] using h₀⟩,
    Outcome.ofProp]
  simp [atom]

end BarLev2021

end

section

open _root_.GuerriniWehbe2025 Exhaustification Plurality _root_.BarLev2021 Presupposition

namespace GuerriniWehbe2025

variable {Atom W : Type*} [DecidableEq Atom] (x : Finset Atom) (P : Atom → W → Prop) (w : W)

/-- The outcome of *the `x` are `P`* at a world, with no alternative pruned. Where the homogeneity
presupposition is false the sentence is a presupposition failure. -/
noncomputable def pluralOutcome : Outcome :=
  .ofProps (pexPlural x x P Set.univ w ≠ .undefined) (pexPlural x x P Set.univ w = .true)
    (pexPlural x x P Set.univ w = .false)

/-- The outcome of *the `x` are not `P`*, with the presupposition projecting through negation. -/
noncomputable def notPluralOutcome : Outcome :=
  .ofProps ((pexPlural x x P Set.univ w)ᶜ ≠ .undefined) ((pexPlural x x P Set.univ w)ᶜ = .true)
    ((pexPlural x x P Set.univ w)ᶜ = .false)

variable {x P}

private theorem pexPlural_ne_undefined_iff_or (h : Separating x (atom P)) (hx : 1 < x.card) :
    pexPlural x x P Set.univ w ≠ .undefined ↔ (∀ a ∈ x, P a w) ∨ ∀ a ∈ x, ¬ P a w := by
  have ht := pexPlural_eq_true_iff (D := x) (w := w) (R := Set.univ)
    (by rwa [Finset.inter_self]) (by rwa [Finset.inter_self]) fun _ _ ↦ trivial
  have hf := pexPlural_eq_false_iff (D := x) (x := x) (P := P) (w := w) (R := Set.univ)
  rw [show (∀ a ∈ x, P a w) ↔ pexPlural x x P Set.univ w = .true by rw [ht]; grind,
    show (∀ a ∈ x, ¬ P a w) ↔ pexPlural x x P Set.univ w = .false by rw [hf]; grind]
  rcases Trivalent.trichotomy (pexPlural x x P Set.univ w) with h | h | h <;> simp [h]

theorem pluralOutcome_eq (h : Separating x (atom P)) (hx : 1 < x.card) :
    pluralOutcome x P w = .ofProps ((∀ a ∈ x, P a w) ∨ ∀ a ∈ x, ¬ P a w)
      (∀ a ∈ x, P a w) (∀ a ∈ x, ¬ P a w) := by
  have ht := pexPlural_eq_true_iff (D := x) (w := w) (R := Set.univ)
    (by rwa [Finset.inter_self]) (by rwa [Finset.inter_self]) fun _ _ ↦ trivial
  rw [pluralOutcome, pexPlural_ne_undefined_iff_or w h hx, ht, pexPlural_eq_false_iff]
  congr 1 <;> simp +contextual

theorem notPluralOutcome_eq (h : Separating x (atom P)) (hx : 1 < x.card) :
    notPluralOutcome x P w = .ofProps ((∀ a ∈ x, P a w) ∨ ∀ a ∈ x, ¬ P a w)
      (∀ a ∈ x, ¬ P a w) (∀ a ∈ x, P a w) := by
  have ht := pexPlural_eq_true_iff (D := x) (w := w) (R := Set.univ)
    (by rwa [Finset.inter_self]) (by rwa [Finset.inter_self]) fun _ _ ↦ trivial
  rw [notPluralOutcome, ne_eq, Trivalent.compl_eq_undefined_iff, ← ne_eq,
    pexPlural_ne_undefined_iff_or w h hx, Trivalent.compl_eq_true_iff,
    Trivalent.compl_eq_false_iff, ht, pexPlural_eq_false_iff]
  congr 1 <;> simp +contextual

end GuerriniWehbe2025

end

end PluralDefinites
