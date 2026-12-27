module

public import Linglib.Semantics.Outcome
public import Studies.Aloni2022
public import Studies.BarLevFox2020
public import Studies.DelPinalBassiSauerland2024
public import Studies.Fox2007

/-!
# Free choice: the outcome maps

This file maps four theories of free choice to an `Outcome`, for `Comparisons/FreeChoice.lean`. Each
map is computed from the model of a study, is stated in a namespace named for that study, and comes
with a characterization.

Two of the theories are of implicature, and for those the literal meaning settles where a sentence
is falsified. That is our assumption and not a claim of the papers.
-/

@[expose] public section

namespace FreeChoice

section

open _root_.Fox2007 Exhaustification Set

namespace Fox2007

variable {W : Type*}
variable (R : SetRel W W) (a b : Set W) (w : W)

/-- The outcome of *you may `a` or `b`* at a world: verified where the doubly exhaustified sentence
is true and falsified where its literal meaning is false. -/
noncomputable def mayOutcome : Outcome :=
  .ofProps True (w ∈ exhIter (sauerlandAlt R.preimage a b) 2 (R.preimage (a ∪ b)))
    (w ∉ R.preimage (a ∪ b))

/-- The outcome of *you may not `a` or `b`* at a world, with the negated alternatives. -/
noncomputable def mayNotOutcome : Outcome :=
  .ofProps True (w ∈ exhIter (compl '' sauerlandAlt R.preimage a b) 2 (R.preimage (a ∪ b))ᶜ)
    (w ∉ (R.preimage (a ∪ b))ᶜ)

variable {R a b}

theorem mayOutcome_eq (ha : (R.preimage a \ R.preimage b).Nonempty)
    (hb : (R.preimage b \ R.preimage a).Nonempty)
    (hfc : ((R.preimage a ∩ R.preimage b) \ R.preimage (a ∩ b)).Nonempty) :
    mayOutcome R a b w = .ofProps True
      ((w ∈ R.preimage a ∧ w ∈ R.preimage b) ∧ w ∉ R.preimage (a ∩ b))
      (w ∉ R.preimage a ∧ w ∉ R.preimage b) := by
  have h : exhIter (sauerlandAlt R.preimage a b) 2 (R.preimage (a ∪ b)) =
      (R.preimage a ∩ R.preimage b) \ R.preimage (a ∩ b) :=
    free_choice (O := R.preimage) (fun _ _ h ↦ SetRel.preimage_mono h)
      (SetRel.preimage_union ..).le ha hb hfc
  rw [mayOutcome, h, SetRel.preimage_union]
  simp only [mem_sdiff, mem_inter_iff, mem_union, not_or]

/-- Where the strongest of a set of alternatives is `p`, and each other alternative can be true
while every alternative that it does not entail is false, iterating exhaustification adds nothing to
`p`. -/
theorem exhIter_two_eq_self {C : Set (Set W)} {p : Set W} (hp : p ∈ C) (h : ∀ q ∈ C, p ⊆ q)
    (hne : ∀ q ∈ C, (exh C q).Nonempty) : exhIter C 2 p = p := by
  have h₁ : exhᴵᴱ C p = p := exhIE_eq_self_of_forall _ _ fun q hq _ ↦ h q hq
  rw [exhIter_two, h₁]
  refine exhIE_eq_self_of_forall _ _ ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨u, hup, hu⟩
  rw [exhIE_eq_exh_of_nonempty _ _ (hne q hq)] at hu
  have : q = p := (hu.2 p hp hup).antisymm (h q hq)
  rw [this, h₁]

theorem mayNotOutcome_eq (ha : (R.preimage a \ R.preimage b).Nonempty)
    (hb : (R.preimage b \ R.preimage a).Nonempty)
    (hfc : ((R.preimage a ∩ R.preimage b) \ R.preimage (a ∩ b)).Nonempty)
    (hn : (R.preimage (a ∪ b))ᶜ.Nonempty) :
    mayNotOutcome R a b w = .ofProp (w ∉ R.preimage a ∧ w ∉ R.preimage b) := by
  have hia : R.preimage (a ∩ b) ⊆ R.preimage a := SetRel.preimage_mono inter_subset_left
  have hib : R.preimage (a ∩ b) ⊆ R.preimage b := SetRel.preimage_mono inter_subset_right
  have h : exhIter (compl '' sauerlandAlt R.preimage a b) 2 (R.preimage (a ∪ b))ᶜ =
      (R.preimage (a ∪ b))ᶜ := by
    refine exhIter_two_eq_self ⟨_, .inl rfl, rfl⟩ ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩
      refine compl_subset_compl.2 ?_
      rcases hr with rfl | rfl | rfl | rfl
      exacts [le_rfl, SetRel.preimage_mono subset_union_left,
        SetRel.preimage_mono subset_union_right,
        SetRel.preimage_mono (inter_subset_left.trans subset_union_left)]
    · obtain ⟨u, hua, hub⟩ := ha
      obtain ⟨v, hvb, hva⟩ := hb
      obtain ⟨x, ⟨hxa, hxb⟩, hx⟩ := hfc
      obtain ⟨y, hy⟩ := hn
      have hU := SetRel.preimage_union (R := R) a b
      rintro _ ⟨r, hr, rfl⟩
      rcases hr with rfl | rfl | rfl | rfl
      · refine ⟨y, hy, ?_⟩
        rintro _ ⟨r, hr, rfl⟩ -
        refine compl_subset_compl.2 ?_
        rcases hr with rfl | rfl | rfl | rfl
        exacts [le_rfl, SetRel.preimage_mono subset_union_left,
          SetRel.preimage_mono subset_union_right,
          SetRel.preimage_mono (inter_subset_left.trans subset_union_left)]
      · refine ⟨v, hva, ?_⟩
        rintro _ ⟨r, hr, rfl⟩ hvr
        rcases hr with rfl | rfl | rfl | rfl
        exacts [absurd (hU ▸ Or.inr hvb) hvr, le_rfl, absurd hvb hvr, compl_subset_compl.2 hia]
      · refine ⟨u, hub, ?_⟩
        rintro _ ⟨r, hr, rfl⟩ hur
        rcases hr with rfl | rfl | rfl | rfl
        exacts [absurd (hU ▸ Or.inl hua) hur, absurd hua hur, le_rfl, compl_subset_compl.2 hib]
      · refine ⟨x, hx, ?_⟩
        rintro _ ⟨r, hr, rfl⟩ hxr
        rcases hr with rfl | rfl | rfl | rfl
        exacts [absurd (hU ▸ Or.inl hxa) hxr, absurd hxa hxr, absurd hxb hxr, le_rfl]
  rw [mayNotOutcome, h, Outcome.ofProp, SetRel.preimage_union]
  simp only [mem_compl_iff, mem_union, not_or]

end Fox2007

end

section

open _root_.BarLevFox2020 Exhaustification ModalLogic SetRel

namespace BarLevFox2020

variable {W : Type*}
variable (R : SetRel W W) (a b : Set W) (w : W)

/-- The outcome of *you may `a` or `b`* at a world: verified where the exhaustified sentence is true
and falsified where its literal meaning is false. -/
noncomputable def mayOutcome : Outcome :=
  .ofProps True (w ∈ exhᴵᴱ⁺ᴵᴵ (fcAlts R a b) (R.preimage (a ∪ b))) (w ∉ R.preimage (a ∪ b))

/-- The outcome of *you may not `a` or `b`* at a world, with the negated alternatives. -/
noncomputable def mayNotOutcome : Outcome :=
  .ofProps True (w ∈ exhᴵᴱ⁺ᴵᴵ (compl '' fcAlts R a b) (R.preimage (a ∪ b))ᶜ)
    (w ∉ (R.preimage (a ∪ b))ᶜ)

variable {R a b}

theorem mayOutcome_eq (hF : FreeChoiceWitnesses R a b) :
    mayOutcome R a b w = .ofProps True
      ((w ∈ R.preimage a ∧ w ∈ R.preimage b) ∧ w ∉ R.preimage (a ∩ b))
      (w ∉ R.preimage a ∧ w ∉ R.preimage b) := by
  rw [mayOutcome, freeChoice hF, preimage_union]
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, not_or]

/-- Every negated alternative is entailed by the negated sentence. -/
theorem compl_preimage_subset_of_mem {q : Set W} (hq : q ∈ compl '' fcAlts R a b) :
    (R.preimage (a ∪ b))ᶜ ⊆ q := by
  obtain ⟨r, hr, rfl⟩ := hq
  refine Set.compl_subset_compl.2 ?_
  rcases hr with rfl | rfl | rfl | rfl
  exacts [le_rfl, preimage_mono Set.subset_union_left, preimage_mono Set.subset_union_right,
    preimage_mono (Set.inter_subset_left.trans Set.subset_union_left)]

theorem mayNotOutcome_eq (hn : (R.preimage (a ∪ b))ᶜ.Nonempty) :
    mayNotOutcome R a b w = .ofProp (w ∉ R.preimage a ∧ w ∉ R.preimage b) := by
  rw [mayNotOutcome, exhII_eq_self_of_forall_subset (fun _ ↦ compl_preimage_subset_of_mem) hn,
    Outcome.ofProp, preimage_union]
  simp only [Set.mem_compl_iff, Set.mem_union, not_or]

end BarLevFox2020

end

section

open _root_.DelPinalBassiSauerland2024 Exhaustification Plurality _root_.BarLevFox2020 ModalLogic
  SetRel ConventionalImplicature

namespace DelPinalBassiSauerland2024

variable {W : Type*}
variable (R : SetRel W W) (a b : Set W) (w : W)

/-- The outcome of *you may `a` or `b`* at a world. Where the presupposition that the disjuncts are
alike is false the sentence is a presupposition failure. -/
noncomputable def mayOutcome : Outcome :=
  .ofProps (pexPossOr R a b w ≠ .undefined) (pexPossOr R a b w = .true)
    (pexPossOr R a b w = .false)

/-- The outcome of *you may not `a` or `b`* at a world, with the presupposition projecting through
negation. -/
noncomputable def mayNotOutcome : Outcome :=
  .ofProps ((pexPossOr R a b w)ᶜ ≠ .undefined) ((pexPossOr R a b w)ᶜ = .true)
    ((pexPossOr R a b w)ᶜ = .false)

variable {R a b}

theorem mayOutcome_eq (hF : FreeChoiceWitnesses R a b) :
    mayOutcome R a b w = .ofProps (w ∈ R.preimage a ↔ w ∈ R.preimage b)
      (w ∈ R.preimage a ∧ w ∈ R.preimage b) (w ∉ R.preimage a ∧ w ∉ R.preimage b) := by
  rw [mayOutcome, pexPossOr_ne_undefined_iff hF, free_choice hF, double_prohibition]

theorem mayNotOutcome_eq (hF : FreeChoiceWitnesses R a b) :
    mayNotOutcome R a b w = .ofProps (w ∈ R.preimage a ↔ w ∈ R.preimage b)
      (w ∉ R.preimage a ∧ w ∉ R.preimage b) (w ∈ R.preimage a ∧ w ∈ R.preimage b) := by
  rw [mayNotOutcome, ne_eq, Trivalent.compl_eq_undefined_iff, ← ne_eq,
    pexPossOr_ne_undefined_iff hF, Trivalent.compl_eq_true_iff, Trivalent.compl_eq_false_iff,
    free_choice hF, double_prohibition]

end DelPinalBassiSauerland2024

end

section

open _root_.Aloni2022 Bilateral Team

namespace Aloni2022

variable {W : Type*} [DecidableEq W] (acc : W → Finset W) (a b : Set W) (w : W)

/-- The model in which the letters are true at the worlds of `a` and of `b`. -/
def permission : Team.Model W Letter := ⟨acc, fun l w ↦ match l with | .a => w ∈ a | .b => w ∈ b⟩

/-- The outcome of *you may `a` or `b`* at a world: verified where the state of just that world
supports the enriched sentence, and falsified where it rejects it. -/
noncomputable def mayOutcome : Outcome :=
  .ofProps True (support (permission acc a b) possAOrB.enrich {w})
    (antiSupport (permission acc a b) possAOrB.enrich {w})

/-- The outcome of *you may not `a` or `b`* at a world. -/
noncomputable def mayNotOutcome : Outcome :=
  .ofProps True (support (permission acc a b) possAOrB.neg.enrich {w})
    (antiSupport (permission acc a b) possAOrB.neg.enrich {w})

theorem support_possAOrB_singleton :
    support (permission acc a b) possAOrB.enrich {w} ↔
      (∃ v ∈ acc w, v ∈ a) ∧ ∃ v ∈ acc w, v ∈ b := by
  have key (l : Letter) : support (permission acc a b) (Formula.atom l).poss.enrich {w} ↔
      ∃ v ∈ acc w, (permission acc a b).val l v := by
    rw [support_enrich_poss, support_poss]
    simp only [Finset.mem_singleton, forall_eq, Finset.singleton_nonempty, and_true,
      Formula.enrich, support_conj, support_atom, support_ne]
    exact ⟨fun ⟨t, ht, ⟨v, hv⟩, h, _⟩ ↦ ⟨v, ht hv, h v hv⟩, fun ⟨v, hv, h⟩ ↦
      ⟨{v}, Finset.singleton_subset_iff.2 hv, Finset.singleton_nonempty v, by simpa using h,
        Finset.singleton_nonempty v⟩⟩
  rw [support_enrich_poss_disj, key, key]
  rfl

theorem antiSupport_possAOrB_singleton :
    antiSupport (permission acc a b) possAOrB.enrich {w} ↔
      (¬ ∃ v ∈ acc w, v ∈ a) ∧ ¬ ∃ v ∈ acc w, v ∈ b := by
  rw [antiSupport_enrich_poss]
  simp only [Finset.mem_singleton, forall_eq, antiSupport_enrich_disj, not_exists, not_and]
  exact and_congr antiSupport_conj_ne antiSupport_conj_ne

theorem mayOutcome_eq :
    mayOutcome acc a b w = .ofProps True ((∃ v ∈ acc w, v ∈ a) ∧ ∃ v ∈ acc w, v ∈ b)
      ((¬ ∃ v ∈ acc w, v ∈ a) ∧ ¬ ∃ v ∈ acc w, v ∈ b) := by
  rw [mayOutcome, support_possAOrB_singleton, antiSupport_possAOrB_singleton]

theorem mayNotOutcome_eq :
    mayNotOutcome acc a b w = .ofProps True
      ((¬ ∃ v ∈ acc w, v ∈ a) ∧ ¬ ∃ v ∈ acc w, v ∈ b)
      ((∃ v ∈ acc w, v ∈ a) ∧ ∃ v ∈ acc w, v ∈ b) := by
  rw [mayNotOutcome, support_enrich_neg, antiSupport_enrich_neg, support_possAOrB_singleton,
    antiSupport_possAOrB_singleton, and_iff_left (Finset.singleton_nonempty w)]

end Aloni2022

end

end FreeChoice
