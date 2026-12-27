module

public import Linglib.Semantics.Outcome
public import Studies.Gajewski2007
public import Studies.Romoli2013b
public import Studies.TheilerEtAl2019

/-!
# Neg-raising: the outcome maps

This file maps three theories of neg-raising to an `Outcome`, for
`Comparisons/NegatedAttitudes.lean`. Each map is computed from the model of a study, is stated in a
namespace named for that study, and comes with a characterization.

One of the theories is of implicature, and for that the literal meaning settles where a sentence is
falsified. That is our assumption and not a claim of the paper.
-/

@[expose] public section

namespace NegatedAttitudes

section

open _root_.Gajewski2007 ModalLogic Presupposition ConventionalImplicature PolarityItem NegRaising
  SetRel

namespace Gajewski2007

variable {W : Type*} {R H : SetRel W W} {w : W}

open Classical in
/-- The outcome of *a thinks that `p`* at a world. Where the excluded middle is false the sentence
is a presupposition failure. -/
noncomputable def thinkOutcome (R H : SetRel W W) (p : Set W) (w : W) : Outcome :=
  let v := box R H (fun u ↦ Trivalent.ofProp (u ∈ p)) w
  .ofProps (v ≠ .undefined) (v = .true) (v = .false)

/-- The outcome of *a doesn't think that `p`* at a world. -/
noncomputable def notThinkOutcome (R H : SetRel W W) (p : Set W) (w : W) : Outcome :=
  .ofProps (negation R H p w ≠ .undefined) (negation R H p w = .true) (negation R H p w = .false)

variable {p : Set W}

open Classical in
private theorem box_ofProp (hw : w ∈ R.dom) :
    (box R H (fun u ↦ Trivalent.ofProp (u ∈ p)) w ≠ .undefined ↔ w ∈ excludedMiddle R p) ∧
      (box R H (fun u ↦ Trivalent.ofProp (u ∈ p)) w = .true ↔ w ∈ R.core p) ∧
        (box R H (fun u ↦ Trivalent.ofProp (u ∈ p)) w = .false ↔ w ∈ R.core pᶜ) := by
  have hd : box R H (fun u ↦ Trivalent.ofProp (u ∈ p)) w ≠ .undefined ↔
      w ∈ excludedMiddle R p := by
    simp [box_ne_undefined_iff, Trivalent.posExt, Trivalent.gapExt, mem_core]
  have hf : box R H (fun u ↦ Trivalent.ofProp (u ∈ p)) w = .false ↔ w ∈ R.core pᶜ := by
    obtain ⟨u, hu⟩ := hw
    simpa [box_eq_false_iff, Box, mem_core] using fun _ ↦ ⟨u, hu⟩
  refine ⟨hd, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, hf⟩
  · refine (hd.1 (by simp [h])).resolve_right fun hn ↦ ?_
    rw [hf.2 hn] at h
    simp at h
  · rcases Trivalent.trichotomy (box R H (fun u ↦ Trivalent.ofProp (u ∈ p)) w) with h' | h' | h'
    · obtain ⟨u, hu⟩ := hw
      exact absurd (h hu) (hf.1 h' hu)
    · exact absurd h' (hd.2 (.inl h))
    · exact h'

theorem thinkOutcome_eq (H : SetRel W W) (p : Set W) (hw : w ∈ R.dom) :
    thinkOutcome R H p w =
      .ofProps (w ∈ excludedMiddle R p) (w ∈ R.core p) (w ∈ R.core pᶜ) := by
  obtain ⟨hd, ht, hf⟩ := box_ofProp (H := H) (p := p) hw
  simp only [thinkOutcome, hd, ht, hf]

theorem notThinkOutcome_eq (H : SetRel W W) (p : Set W) (hw : w ∈ R.dom) :
    notThinkOutcome R H p w =
      .ofProps (w ∈ excludedMiddle R p) (w ∈ R.core pᶜ) (w ∈ R.core p) := by
  obtain ⟨hd, ht, hf⟩ := box_ofProp (H := H) (p := p) hw
  simp only [notThinkOutcome, negation, Pi.compl_apply, ne_eq, Trivalent.compl_eq_undefined_iff,
    Trivalent.compl_eq_true_iff, Trivalent.compl_eq_false_iff]
  rw [← ne_eq, hd, ht, hf]

end Gajewski2007

end

section

open _root_.TheilerEtAl2019 Inquisitive Inquisitive.Proposition

namespace TheilerEtAl2019

variable {W : Type*}

open SetRel NegRaising

variable {R : SetRel W W}

/-- The outcome of *a thinks that `p`* at a world, for a subject whose doxastic state is given by
`R`. -/
noncomputable def thinkOutcome (R : SetRel W W) (p : Set W) (w : W) : Outcome :=
  let v := NegRaising.ofModalBase (fun w ↦ {u | w ~[R] u}) (ofSet p) w
  .ofProps (v ≠ .undefined) (v = .true) (v = .false)

/-- The outcome of *a doesn't think that `p`* at a world. -/
noncomputable def notThinkOutcome (R : SetRel W W) (p : Set W) (w : W) : Outcome :=
  let v := (NegRaising.ofModalBase (fun w ↦ {u | w ~[R] u}) (ofSet p) w)ᶜ
  .ofProps (v ≠ .undefined) (v = .true) (v = .false)

/-- With a declarative complement the outcomes are those of the presuppositional account of
[gajewski-2007]. -/
theorem thinkOutcome_eq_gajewski (R H : SetRel W W) (p : Set W) (w : W) :
    thinkOutcome R p w = Gajewski2007.thinkOutcome R H p w := by
  simp only [thinkOutcome, Gajewski2007.thinkOutcome, ofModalBase_ofSet_eq_box R H]

theorem notThinkOutcome_eq_gajewski (R H : SetRel W W) (p : Set W) (w : W) :
    notThinkOutcome R p w = Gajewski2007.notThinkOutcome R H p w := by
  simp only [notThinkOutcome, Gajewski2007.notThinkOutcome, ofModalBase_ofSet_eq_box R H, negation,
    Pi.compl_apply]

end TheilerEtAl2019

end

section

open _root_.Romoli2013b Exhaustification NegRaising PolarityItem SetRel

namespace Romoli2013b

variable {W : Type*} {R : SetRel W W} {w : W}

/-- The outcome of *a thinks that `p`* at a world: verified where the exhaustified sentence is true
and falsified where its literal meaning is false. -/
noncomputable def thinkOutcome (R : SetRel W W) (p : Set W) (w : W) : Outcome :=
  .ofProps True (w ∈ exh {R.core p, excludedMiddle R p} (R.core p)) (w ∉ R.core p)

/-- The outcome of *a doesn't think that `p`* at a world. -/
noncomputable def notThinkOutcome (R : SetRel W W) (p : Set W) (w : W) : Outcome :=
  .ofProps True (w ∈ exhNot R p) (w ∉ (R.core p)ᶜ)

theorem thinkOutcome_eq (R : SetRel W W) (p : Set W) (w : W) :
    thinkOutcome R p w = .ofProp (w ∈ R.core p) := by
  rw [thinkOutcome, show exh {R.core p, excludedMiddle R p} (R.core p) = R.core p from
    exh_of_monotone (f := id) monotone_id R p, Outcome.ofProp]

theorem notThinkOutcome_eq (p : Set W) (hw : w ∈ R.dom) :
    notThinkOutcome R p w = .ofProps True (w ∈ R.core pᶜ) (w ∈ R.core p) := by
  rw [notThinkOutcome, exhNot_eq]
  simp only [Set.mem_inter_iff, hw, true_and, Set.mem_compl_iff, not_not]

/-- Where a negated neg-raising predicate stands over another, its strengthened meaning is
anti-additive in the complement, whichever predicate is on top. -/
theorem isAntiAdditive_stack (R₁ R₂ : SetRel W W) :
    Negation.HasStrength (fun p ↦ {w | IsGreatest {i | w ∈ stackAlternatives R₁ R₂ p i} (0, 0)})
      .antiAdditive := by
  rw [show (fun p ↦ {w | IsGreatest {i | w ∈ stackAlternatives R₁ R₂ p i} (0, 0)}) =
      fun p ↦ Gajewski2007.every R₁ (Gajewski2007.every R₂ pᶜ) from
    funext fun p ↦ Set.ext fun _ ↦ isGreatest_stack R₁ R₂ p]
  exact Gajewski2007.isAntiAdditive_every
    (Gajewski2007.isAntiAdditive_every (Negation.hasStrength_compl _))

end Romoli2013b

end

end NegatedAttitudes
