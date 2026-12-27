module

public import Studies.Lewis1973b
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

/-!
# Which inferences come with which assumptions about similarity

Lewis's variably strict conditional leaves open what similarity is like. Four assumptions about it are
debated: that no world is closer to a world than itself, that every other world is less close, that
every possible antecedent has closest worlds, and that it never has two. This file settles, for every
choice among the four and twelve inferences discussed for counterfactuals, whether the inference is valid
wherever the assumptions hold.

| Inference | Valid given |
|---|---|
| conjoined consequents, reasoning by cases, cautious and rational strengthening | nothing further |
| modus ponens | weak centering |
| conjunctive sufficiency | centering, or weak centering and uniqueness |
| consequences of infinitely many consequents | the Limit Assumption |
| conditional excluded middle, *might* amounts to *would* | uniqueness |
| strengthening the antecedent, transitivity, contraposition | no choice of the four |

The table is `Follows`, and `follows_iff` proves it both ways: an inference in it is valid on every
model that satisfies the assumptions, and any other fails on one that does. Uniqueness is Stalnaker's
Assumption, which has the Limit Assumption as a part.

## Implementation notes

Similarity is a total preorder at every world and every world is accessible. On a preorder that is
not total, rational strengthening can fail
(`Conditional.exists_not_isRational_closestImp`).

An inference is valid on a model if it preserves truth at every world for every choice of
propositions.

The last section gives a countermodel on four worlds for each inference that can fail, as the page of
`scripts/gen_counterfactuals_page.py` shows them. They are finite, so the Limit Assumption holds in all of
them.

## References

* [lewis-1973b]
* [stalnaker-1968]
* [stalnaker-1981]
-/

@[expose] public section

namespace Counterfactuals

open Conditional Set

variable {W : Type} {ord : W → Preorder W}

/-- *If p, it would be that q*, with every world accessible. -/
abbrev would (ord : W → Preorder W) (p q : Set W) : Set W :=
  variablyStrictImp (fun _ ↦ univ) ord p q

/-! ### The assumptions -/

/-- The assumptions about similarity. -/
inductive Assumption where
  /-- No world is closer to a world than itself. -/
  | weakCentering
  /-- Every other world is less close to a world than itself. -/
  | centering
  /-- Every antecedent-world has a closest one at least as close. -/
  | limit
  /-- Every possible antecedent has exactly one closest world. -/
  | uniqueness
  deriving DecidableEq, Repr, Fintype

/-- The assumption holds of similarity at every world. -/
def Assumption.Holds (ord : W → Preorder W) : Assumption → Prop
  | weakCentering => IsWeaklyCentered ord
  | centering => IsCentered ord
  | limit => ∀ w p, LimitAssumption (fun _ ↦ univ) ord w p
  | uniqueness => ∀ w, StalnakerAssumption (fun _ ↦ univ) ord w

/-! ### The inferences -/

/-- The inferences. -/
inductive Inference where
  /-- From *if A, B* and *if A, C* to *if A, B and C*. -/
  | conjunction
  /-- From *if A, C* and *if B, C* to *if A or B, C*. -/
  | cases
  /-- From *if A, B* and *if A, C* to *if A and B, C*. -/
  | cautious
  /-- From *if A, C* and *if A, might B* to *if A and B, C*. -/
  | rational
  /-- From *if A, B* for each `B` of any set to *if A, C*, where they jointly entail `C`. -/
  | infinitary
  /-- From *if A, C* and `A` to `C`. -/
  | modusPonens
  /-- From `A` and `C` to *if A, C*. -/
  | conjunctiveSufficiency
  /-- *If A, C* or *if A, not C*. -/
  | excludedMiddle
  /-- From *if A, might C* to *if A, C*, where `A` is possible. -/
  | mightWould
  /-- From *if A, C* to *if A and B, C*. -/
  | strengthening
  /-- From *if A, B* and *if B, C* to *if A, C*. -/
  | transitivity
  /-- From *if A, C* to *if not C, not A*. -/
  | contraposition
  deriving DecidableEq, Repr, Fintype

/-- The inference preserves truth at every world. -/
def Inference.Holds (ord : W → Preorder W) : Inference → Prop
  | conjunction => ∀ a b c, would ord a b ∩ would ord a c ⊆ would ord a (b ∩ c)
  | cases => ∀ a b c, would ord a c ∩ would ord b c ⊆ would ord (a ∪ b) c
  | cautious => ∀ a b c, would ord a b ∩ would ord a c ⊆ would ord (a ∩ b) c
  | rational => ∀ a b c, would ord a c ∩ might (would ord) a b ⊆ would ord (a ∩ b) c
  | infinitary => ∀ a (Γ : Set (Set W)) c, ⋂₀ Γ ⊆ c → ⋂ b ∈ Γ, would ord a b ⊆ would ord a c
  | modusPonens => ∀ a c, would ord a c ∩ a ⊆ c
  | conjunctiveSufficiency => ∀ a c, a ∩ c ⊆ would ord a c
  | excludedMiddle => ∀ a c, would ord a c ∪ would ord a cᶜ = univ
  | mightWould => ∀ a c, a.Nonempty → might (would ord) a c ⊆ would ord a c
  | strengthening => ∀ a b c, would ord a c ⊆ would ord (a ∩ b) c
  | transitivity => ∀ a b c, would ord a b ∩ would ord b c ⊆ would ord a c
  | contraposition => ∀ a c, would ord a c ⊆ would ord cᶜ aᶜ

/-- The table: whether an inference is valid given some assumptions. -/
def Follows (S : Finset Assumption) : Inference → Prop
  | .conjunction | .cases | .cautious | .rational => True
  | .infinitary => .limit ∈ S ∨ .uniqueness ∈ S
  | .modusPonens => .weakCentering ∈ S ∨ .centering ∈ S
  | .conjunctiveSufficiency => .centering ∈ S ∨ (.weakCentering ∈ S ∧ .uniqueness ∈ S)
  | .excludedMiddle | .mightWould => .uniqueness ∈ S
  | .strengthening | .transitivity | .contraposition => False

instance (S : Finset Assumption) (P : Inference) : Decidable (Follows S P) := by
  cases P <;> unfold Follows <;> infer_instance

/-! ### What the assumptions give -/

/-- Weak centering and uniqueness together give centering: a world is among those closest to it, and
no other is. -/
theorem isCentered_of_uniqueness [IsWeaklyCentered ord]
    (h : ∀ w, StalnakerAssumption (fun _ ↦ univ) ord w) : IsCentered ord where
  lt w v hne := by
    refine ((ord w).lt_iff_le_not_ge _ _).2 ⟨IsWeaklyCentered.le ord w v, fun hle ↦ ?_⟩
    obtain ⟨x, hx⟩ := h w {w, v} ⟨w, trivial, .inl rfl⟩
    have hw : w ∈ (ord w).minimals (univ ∩ {w, v}) :=
      ⟨⟨trivial, .inl rfl⟩, fun u _ _ ↦ IsWeaklyCentered.le ord w u⟩
    have hv : v ∈ (ord w).minimals (univ ∩ {w, v}) :=
      ⟨⟨trivial, .inr rfl⟩, fun u _ _ ↦
        (ord w).le_trans _ _ _ hle (IsWeaklyCentered.le ord w u)⟩
    rw [hx] at hw hv
    exact hne (hw.trans hv.symm)

theorem holds_of_follows [ht : ∀ w, Std.Total (ord w).le] {S : Finset Assumption}
    (hS : ∀ a ∈ S, a.Holds ord) {P : Inference} (h : Follows S P) : P.Holds ord := by
  have pref (w) := isPreferential_variablyStrictImp (access := fun _ ↦ univ) (i := w) (ord := ord)
  have rat (w) := isRational_variablyStrictImp (access := fun _ ↦ univ) (i := w) (ord := ord)
  have cs (hc : IsCentered ord) : Inference.conjunctiveSufficiency.Holds ord := fun _ _ ↦
    inter_subset_variablyStrictImp fun _ ↦ trivial
  have mp (hc : IsWeaklyCentered ord) : Inference.modusPonens.Holds ord := fun _ _ _ hw ↦
    variablyStrictImp_subset_materialImp (fun _ ↦ trivial) hw.1 hw.2
  cases P with
  | conjunction => exact fun _ _ _ w hw ↦ (pref w).and hw.1 hw.2
  | cases => exact fun _ _ _ w hw ↦ (pref w).or hw.1 hw.2
  | cautious => exact fun _ _ _ w hw ↦ (pref w).cautiousMonotonicity hw.1 hw.2
  | rational => exact fun _ _ _ w hw ↦ (rat w).rationalMonotonicity hw.1 hw.2
  | infinitary =>
    have hl : ∀ w p, LimitAssumption (fun _ ↦ univ) ord w p :=
      h.elim (fun h ↦ hS _ h) fun h w p ↦ StalnakerAssumption.limitAssumption (hS _ h w) p
    exact fun a Γ c hc w hw ↦ forall_mem_variablyStrictImp_of_sInter_subset_iff.2 (hl w a) Γ c hc
      fun r hr ↦ mem_iInter₂.1 hw r hr
  | modusPonens =>
    exact h.elim (fun h ↦ mp (hS _ h)) fun h ↦
      have : IsCentered ord := hS _ h
      mp inferInstance
  | conjunctiveSufficiency =>
    exact h.elim (fun h ↦ cs (hS _ h)) fun h ↦
      have : IsWeaklyCentered ord := hS _ h.1
      cs (isCentered_of_uniqueness (hS _ h.2))
  | excludedMiddle =>
    exact fun a c ↦ eq_univ_of_forall fun w ↦
      stalnakerAssumption_iff_forall_mem_or_compl.1 (hS _ h w) a c
  | mightWould =>
    exact fun a c ha w hw ↦ (StalnakerAssumption.mem_might_iff (hS _ h w)
      (by rwa [univ_inter])).1 hw
  | strengthening | transitivity | contraposition => exact h.elim

/-! ### Models where inferences fail -/

/-- Similarity by a rank for each world, the lower the closer. -/
abbrev ranked (r : W → W → ℕ) (w : W) : Preorder W := Preorder.lift (r w)

instance (r : W → W → ℕ) (w : W) : Std.Total (ranked r w).le := ⟨fun a b ↦ le_total (r w a) (r w b)⟩

theorem mem_would_ranked [Finite W] {r : W → W → ℕ} {p q : Set W} {w : W} :
    w ∈ would (ranked r) p q ↔ ∀ v ∈ p, (∀ u ∈ p, r w v ≤ r w u) → v ∈ q := by
  rw [would, ← orderingImp_eq_variablyStrictImp_of_finite fun _ ↦ finite_univ, mem_orderingImp,
    univ_inter]
  refine forall_congr' fun v ↦ ?_
  rw [Preorder.mem_minimals_iff_forall_le]
  exact and_imp

theorem limit_ranked [Finite W] (r : W → W → ℕ) : Assumption.limit.Holds (ranked r) := fun _ ↦
  forall_limitAssumption_iff.2 finite_univ.wellFoundedOn

theorem uniqueness_ranked [Finite W] {r : W → W → ℕ} (h : ∀ w, Function.Injective (r w)) :
    Assumption.uniqueness.Holds (ranked r) := fun w ↦
  stalnakerAssumption_iff_limitAssumption.2 ⟨limit_ranked r w, fun _ _ hx _ hy ↦
    h w (le_antisymm (Preorder.mem_minimals_iff_forall_le.1 hx |>.2 _ hy.1)
      (Preorder.mem_minimals_iff_forall_le.1 hy |>.2 _ hx.1))⟩

/-- Of two worlds, the other is always closer. -/
def otherCloser (w v : Fin 2) : ℕ := if v = w then 1 else 0

/-- Two worlds are equally close to each. -/
def tied (_ _ : Fin 2) : ℕ := 0

/-- Of three worlds, the two others are always tied. -/
def othersTied (w v : Fin 3) : ℕ := if v = w then 0 else 1

/-- Three worlds in a circle, the next closer than the one after it. -/
def circle (w v : Fin 3) : ℕ := (v - w).val

/-- The lengths of a line, similar as they are close, are centered, so the Limit Assumption fails under
centering ([lewis-1973b] §1.4). -/
theorem centering_lineSim : Assumption.centering.Holds Lewis1973b.lineSim where
  lt w v h := ((Lewis1973b.lineSim w).lt_iff_le_not_ge _ _).2 (by
    change |w - w| ≤ |v - w| ∧ ¬ |v - w| ≤ |w - w|
    rw [sub_self, abs_zero, not_le]
    exact ⟨abs_nonneg _, abs_pos.2 (sub_ne_zero.2 h.symm)⟩)

theorem not_infinitary_lineSim : ¬ Inference.infinitary.Holds Lewis1973b.lineSim := fun h ↦ by
  have hl : LimitAssumption (fun _ ↦ univ) Lewis1973b.lineSim (0 : ℝ) (Ioi 1) :=
    forall_mem_variablyStrictImp_of_sInter_subset_iff.1 fun Γ c hc hw ↦
      h (Ioi 1) Γ c hc (mem_iInter₂.2 hw)
  obtain ⟨v, hv, -⟩ := hl 2 ⟨trivial, one_lt_two⟩
  rw [univ_inter, Lewis1973b.minimals_lineSim zero_le_one] at hv
  exact hv

instance (w : ℝ) : Std.Total (Lewis1973b.lineSim w).le := ⟨fun a b ↦ le_total |a - w| |b - w|⟩

theorem not_modusPonens_otherCloser : ¬ Inference.modusPonens.Holds (ranked otherCloser) := fun h ↦
  absurd (h univ {1} ⟨mem_would_ranked.2 (by simp [otherCloser]), mem_univ 0⟩) (by decide)

theorem not_conjunctiveSufficiency_otherCloser :
    ¬ Inference.conjunctiveSufficiency.Holds (ranked otherCloser) := fun h ↦
  absurd (mem_would_ranked.1 (h univ {0} (show (0 : Fin 2) ∈ univ ∩ {0} from ⟨trivial, rfl⟩)) 1 trivial
    fun u _ ↦ by revert u; decide) (by decide)

theorem not_conjunctiveSufficiency_tied :
    ¬ Inference.conjunctiveSufficiency.Holds (ranked tied) := fun h ↦
  absurd (mem_would_ranked.1 (h univ {0} (show (0 : Fin 2) ∈ univ ∩ {0} from ⟨trivial, rfl⟩)) 1 trivial
    fun u _ ↦ by revert u; decide) (by decide)

theorem not_excludedMiddle_othersTied : ¬ Inference.excludedMiddle.Holds (ranked othersTied) :=
  fun h ↦ by
    have hmin : ∀ v ∈ ({1, 2} : Set (Fin 3)), ∀ u ∈ ({1, 2} : Set (Fin 3)),
        othersTied 0 v ≤ othersTied 0 u := by
      simp [othersTied]
    rcases (h {1, 2} {1}).ge (mem_univ 0) with h | h
    · exact absurd (mem_would_ranked.1 h 2 (.inr rfl) (hmin 2 (.inr rfl))) (by decide)
    · exact mem_would_ranked.1 h 1 (.inl rfl) (hmin 1 (.inl rfl)) rfl

/-- *Might* amounts to *would* only where conditional excluded middle holds. -/
theorem excludedMiddle_of_mightWould (h : Inference.mightWould.Holds ord) :
    Inference.excludedMiddle.Holds ord := fun a c ↦ eq_univ_of_forall fun w ↦ by
  rcases a.eq_empty_or_nonempty with rfl | ha
  · exact .inl fun u hu ↦ absurd hu.2 (notMem_empty u)
  · exact or_iff_not_imp_right.2 fun hn ↦ h a c ha hn

theorem not_strengthening_circle : ¬ Inference.strengthening.Holds (ranked circle) := fun h ↦ by
  have h₁ : (0 : Fin 3) ∈ would (ranked circle) {1, 2} {1} := mem_would_ranked.2 fun v hv hu ↦ by
    rcases hv with rfl | rfl
    exacts [rfl, absurd (hu 1 (.inl rfl)) (by decide)]
  exact absurd (mem_would_ranked.1 (h {1, 2} {2} {1} h₁) 2 ⟨.inr rfl, rfl⟩
    fun u hu ↦ by rw [show u = 2 from hu.2]) (by decide)

/-- Transitivity gives strengthening, as *if A and B, A* always holds. -/
theorem strengthening_of_transitivity (h : Inference.transitivity.Holds ord) :
    Inference.strengthening.Holds ord := fun a b c w hw ↦ h (a ∩ b) a c
  ⟨(isPreferential_variablyStrictImp (access := fun _ ↦ univ) (i := w) (ord := ord)).of_subset
    inter_subset_left, hw⟩

/-- Contraposition gives strengthening, as the consequent of a conditional can be weakened. -/
theorem strengthening_of_contraposition (h : Inference.contraposition.Holds ord) :
    Inference.strengthening.Holds ord := fun a b c w hw ↦ by
  have h₁ := (isPreferential_variablyStrictImp (access := fun _ ↦ univ) (i := w)
    (ord := ord)).rightWeakening (h a c hw) (compl_subset_compl.2 (inter_subset_left (t := b)))
  simpa only [compl_compl] using h cᶜ (a ∩ b)ᶜ h₁

/-! ### The table -/

theorem injective_circle (w : Fin 3) : Function.Injective (circle w) := by
  revert w
  decide

/-- An inference is valid on every model that satisfies the assumptions exactly if the table says
so. -/
theorem follows_iff (S : Finset Assumption) (P : Inference) :
    (∀ (W : Type) (ord : W → Preorder W), (∀ w, Std.Total (ord w).le) →
      (∀ a ∈ S, a.Holds ord) → P.Holds ord) ↔ Follows S P := by
  refine ⟨fun h ↦ by_contra fun hn ↦ ?_, fun h W ord _ hS ↦ holds_of_follows hS h⟩
  -- the inferences that no choice validates fail on the circle, where all four assumptions hold
  have never : ¬ Inference.strengthening.Holds (ranked circle) ∧
      ∀ a ∈ S, a.Holds (ranked circle) := by
    have hu : Assumption.uniqueness.Holds (ranked circle) := uniqueness_ranked injective_circle
    have hw : IsWeaklyCentered (ranked circle) := ⟨fun w v ↦ by
      change circle w w ≤ circle w v
      revert w v
      decide⟩
    refine ⟨not_strengthening_circle, fun a _ ↦ ?_⟩
    cases a
    exacts [hw, isCentered_of_uniqueness hu, limit_ranked _, hu]
  have noUnique (hS : .uniqueness ∉ S) : ∀ a ∈ S, a.Holds (ranked othersTied) := by
    have hc : IsCentered (ranked othersTied) := ⟨fun w v hne ↦ by
      change othersTied w w < othersTied w v
      simp [othersTied, hne.symm]⟩
    intro a ha
    cases a
    exacts [(inferInstance : IsWeaklyCentered (ranked othersTied)), hc, limit_ranked _,
      absurd ha hS]
  have noCenter (hw : .weakCentering ∉ S) (hc : .centering ∉ S) :
      ∀ a ∈ S, a.Holds (ranked otherCloser) := by
    intro a ha
    cases a
    exacts [absurd ha hw, absurd ha hc, limit_ranked _, uniqueness_ranked (by decide)]
  cases P with
  | conjunction | cases | cautious | rational => exact hn trivial
  | infinitary =>
    have hn := not_or.1 hn
    refine not_infinitary_lineSim (h ℝ _ inferInstance fun a ha ↦ ?_)
    have hc : IsCentered Lewis1973b.lineSim := centering_lineSim
    cases a
    exacts [(inferInstance : IsWeaklyCentered Lewis1973b.lineSim), hc, absurd ha hn.1,
      absurd ha hn.2]
  | modusPonens =>
    have hn := not_or.1 hn
    exact not_modusPonens_otherCloser (h _ _ inferInstance (noCenter hn.1 hn.2))
  | conjunctiveSufficiency =>
    have hn := not_or.1 hn
    by_cases hw : .weakCentering ∈ S
    · refine not_conjunctiveSufficiency_tied (h _ _ inferInstance fun a ha ↦ ?_)
      cases a
      exacts [⟨fun _ _ ↦ le_refl 0⟩, absurd ha hn.1, limit_ranked _, absurd ⟨hw, ha⟩ hn.2]
    · exact not_conjunctiveSufficiency_otherCloser (h _ _ inferInstance (noCenter hw hn.1))
  | excludedMiddle => exact not_excludedMiddle_othersTied (h _ _ inferInstance (noUnique hn))
  | mightWould =>
    exact not_excludedMiddle_othersTied
      (excludedMiddle_of_mightWould (h _ _ inferInstance (noUnique hn)))
  | strengthening => exact never.1 (h _ _ inferInstance never.2)
  | transitivity =>
    exact never.1 (strengthening_of_transitivity (h _ _ inferInstance never.2))
  | contraposition =>
    exact never.1 (strengthening_of_contraposition (h _ _ inferInstance never.2))

/-! ### Countermodels

A model here has four worlds, of which `0` is the actual one, a rank for each, and three propositions. -/

section Countermodel

/-- The worlds of a proposition that are closest. -/
def closest (r : Fin 4 → ℕ) (a : Finset (Fin 4)) : Finset (Fin 4) :=
  a.filter fun v ↦ ∀ u ∈ a, r v ≤ r u

/-- *If a, it would be that c* is true at the actual world exactly if the closest worlds of `a` are
worlds of `c`. -/
theorem mem_would_iff_closest (r : Fin 4 → Fin 4 → ℕ) (a c : Finset (Fin 4)) :
    0 ∈ would (ranked r) ↑a ↑c ↔ closest (r 0) a ⊆ c := by
  rw [mem_would_ranked]
  simp only [Finset.mem_coe, closest, Finset.subset_iff, Finset.mem_filter, and_imp]

/-- The assumption holds of similarity to the actual world. -/
def Assumption.HoldsAt (r : Fin 4 → ℕ) : Assumption → Prop
  | weakCentering => ∀ v, r 0 ≤ r v
  | centering => ∀ v, 0 ≠ v → r 0 < r v
  | limit => True
  | uniqueness => Function.Injective r

instance (r : Fin 4 → ℕ) (a : Assumption) : Decidable (a.HoldsAt r) := by
  cases a <;> unfold Assumption.HoldsAt <;> infer_instance

theorem uniqueness_holdsAt_iff (r : Fin 4 → Fin 4 → ℕ) (w : Fin 4) :
    StalnakerAssumption (fun _ ↦ univ) (ranked r) w ↔ Function.Injective (r w) := by
  rw [stalnakerAssumption_iff_limitAssumption, and_iff_right (limit_ranked r w)]
  refine ⟨fun h a b hab ↦ ?_, fun h _ _ hx _ hy ↦
    h (le_antisymm (Preorder.mem_minimals_iff_forall_le.1 hx |>.2 _ hy.1)
      (Preorder.mem_minimals_iff_forall_le.1 hy |>.2 _ hx.1))⟩
  have hle (x y : Fin 4) (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) : r w x ≤ r w y := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hab]
  exact h {a, b} (x := a) (Preorder.mem_minimals_iff_forall_le.2
      ⟨⟨trivial, .inl rfl⟩, fun y hy ↦ hle a y (.inl rfl) hy.2⟩)
    (Preorder.mem_minimals_iff_forall_le.2
      ⟨⟨trivial, .inr rfl⟩, fun y hy ↦ hle b y (.inr rfl) hy.2⟩)

/-- The premises of an inference are true at the actual world and its conclusion is not. The inference
from infinitely many premises has no counterexample among finitely many worlds. -/
def Inference.FailsAt (r : Fin 4 → ℕ) (a b c : Finset (Fin 4)) : Inference → Prop
  | conjunction => closest r a ⊆ b ∧ closest r a ⊆ c ∧ ¬ closest r a ⊆ b ∩ c
  | cases => closest r a ⊆ c ∧ closest r b ⊆ c ∧ ¬ closest r (a ∪ b) ⊆ c
  | cautious => closest r a ⊆ b ∧ closest r a ⊆ c ∧ ¬ closest r (a ∩ b) ⊆ c
  | rational => closest r a ⊆ c ∧ ¬ closest r a ⊆ bᶜ ∧ ¬ closest r (a ∩ b) ⊆ c
  | infinitary => False
  | modusPonens => closest r a ⊆ c ∧ 0 ∈ a ∧ 0 ∉ c
  | conjunctiveSufficiency => 0 ∈ a ∧ 0 ∈ c ∧ ¬ closest r a ⊆ c
  | excludedMiddle => ¬ closest r a ⊆ c ∧ ¬ closest r a ⊆ cᶜ
  | mightWould => a.Nonempty ∧ ¬ closest r a ⊆ cᶜ ∧ ¬ closest r a ⊆ c
  | strengthening => closest r a ⊆ c ∧ ¬ closest r (a ∩ b) ⊆ c
  | transitivity => closest r a ⊆ b ∧ closest r b ⊆ c ∧ ¬ closest r a ⊆ c
  | contraposition => closest r a ⊆ c ∧ ¬ closest r cᶜ ⊆ aᶜ

instance (r : Fin 4 → ℕ) (a b c : Finset (Fin 4)) (P : Inference) :
    Decidable (P.FailsAt r a b c) := by
  cases P <;> unfold Inference.FailsAt <;> infer_instance

/-- A model on four worlds in which an inference fails. -/
structure Counterexample where
  /-- The inference. -/
  inference : Inference
  /-- The ranks. -/
  rank : Fin 4 → ℕ
  /-- The three propositions. -/
  props : Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4)

/-- The countermodels that the page shows. -/
def counterexamples : List Counterexample :=
  [⟨.modusPonens, ![1, 0, 2, 3], {0, 1}, ∅, {1}⟩,
    ⟨.conjunctiveSufficiency, ![0, 0, 1, 2], {0, 1}, ∅, {0}⟩,
    ⟨.conjunctiveSufficiency, ![1, 0, 2, 3], {0, 1}, ∅, {0}⟩,
    ⟨.excludedMiddle, ![0, 1, 1, 2], {1, 2}, ∅, {1}⟩,
    ⟨.mightWould, ![0, 1, 1, 2], {1, 2}, ∅, {1}⟩,
    ⟨.strengthening, ![0, 1, 2, 3], {1, 2}, {2}, {1}⟩,
    ⟨.transitivity, ![0, 1, 2, 3], {2}, {1, 2}, {1}⟩,
    ⟨.contraposition, ![0, 1, 2, 3], {1, 2}, ∅, {0, 1}⟩]

theorem counterexamples_fail :
    ∀ e ∈ counterexamples, e.inference.FailsAt e.rank e.props.1 e.props.2.1 e.props.2.2 := by
  decide

/-- Whenever the table denies an inference, one of the models is a counterexample that satisfies the
assumptions, except for the inference from infinitely many premises. -/
theorem exists_counterexample (S : Finset Assumption) (P : Inference) (hP : P ≠ .infinitary)
    (h : ¬ Follows S P) :
    ∃ e ∈ counterexamples, e.inference = P ∧ ∀ a ∈ S, a.HoldsAt e.rank := by
  revert S
  cases P <;> first | exact absurd rfl hP | decide

end Countermodel

end Counterfactuals
