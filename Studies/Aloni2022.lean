module

public import Linglib.Logic.Team.Bilateral.Classical
public import Linglib.Logic.Team.Bilateral.FreeChoice
public import Linglib.Semantics.Outcome

/-!
# Aloni (2022): free choice and the neglect of the empty state

In bilateral state-based modal logic a state supports a disjunction when it splits into a part
supporting each disjunct, and one of the parts may be empty. Pragmatic enrichment conjoins the
non-emptiness atom `NE` to every subformula, which rules the empty part out. The paper
illustrates free choice on four worlds `w_ab`, `w_a`, `w_b`, `w_∅` named for the letters true at
them, and we check two of its figures.

* Narrow scope, at the state `{w_ab}`. Where `w_ab` sees only `w_a`, the state supports
  `◇(a ∨ b)` and neither `◇b` nor the enriched `[◇(a ∨ b)]⁺`. Where `w_ab` sees `w_a` and `w_b`,
  it supports `[◇(a ∨ b)]⁺`.
* Wide scope, at the state `{w_a, w_b}`, where enrichment and an indisputable relation are both
  needed. Where both worlds see only `w_b`, the relation is indisputable and the state supports
  `◇a ∨ ◇b` but not `◇a`. Where each world sees only itself, the state supports the enriched
  `[◇a ∨ ◇b]⁺` and still not `◇a`.

## References

* [aloni-2022]
-/

@[expose] public section

namespace Aloni2022

open Bilateral Team

/-- The four worlds of the figures, named for the letters true at them. -/
inductive World where
  | ab | a | b | none
  deriving DecidableEq

/-- The two proposition letters. -/
inductive Letter where
  | a | b

/-- A letter is true at the worlds whose name contains it. -/
def val : Letter → World → Prop
  | .a, w => w = .ab ∨ w = .a
  | .b, w => w = .ab ∨ w = .b

/-! ### Narrow scope -/

/-- Figure 4(a): `w_ab` sees only `w_a`. -/
def oneSuccessor : Team.Model World Letter := ⟨fun w ↦ if w = .ab then {.a} else ∅, val⟩

/-- Figure 4(b): `w_ab` sees `w_a` and `w_b`. -/
def twoSuccessors : Team.Model World Letter := ⟨fun w ↦ if w = .ab then {.a, .b} else ∅, val⟩

/-- The formula `◇(a ∨ b)`. -/
abbrev possAOrB : Formula Letter := .poss (.disj (.atom .a) (.atom .b))

-- Figure 4(a): the state supports the classical `◇(a ∨ b)`
theorem support_possAOrB_oneSuccessor : support oneSuccessor possAOrB {.ab} :=
  (support_iff_forall_realize (.poss (.disj (.atom _) (.atom _)))).2 <| by
    simp [oneSuccessor, val]

theorem not_support_poss_b_oneSuccessor :
    ¬ support oneSuccessor (.poss (.atom .b)) {.ab} := fun h ↦ by
  simpa [oneSuccessor, val] using (support_iff_forall_realize (.poss (.atom _))).1 h

/-- Figure 4(a): a state can support `◇(a ∨ b)` without supporting its enrichment, since the
disjunct `b` is not a possibility there. -/
theorem not_support_enrich_oneSuccessor : ¬ support oneSuccessor possAOrB.enrich {.ab} :=
  fun h ↦ not_support_poss_b_oneSuccessor (narrowScopeFC (.atom _) (.atom _) h).2

/-- Figure 4(b): with both disjuncts possible, the state supports the enriched `[◇(a ∨ b)]⁺`. -/
theorem support_enrich_twoSuccessors : support twoSuccessors possAOrB.enrich {.ab} := by
  refine ⟨mem_poss.2 fun w hw ↦ ⟨{.a, .b}, ?_, Finset.insert_nonempty _ _,
    ⟨?_, support_ne.2 (Finset.insert_nonempty _ _)⟩⟩, support_ne.2 (Finset.singleton_nonempty _)⟩
  · obtain rfl : w = .ab := by simpa using hw
    simp [twoSuccessors]
  · exact support_disj.2 ⟨{.a}, by simp [Formula.enrich, twoSuccessors, val], {.b},
      by simp [Formula.enrich, twoSuccessors, val], by decide⟩

/-! ### Wide scope -/

/-- Figure 5(a): `w_a` and `w_b` both see only `w_b`. -/
def sharedSuccessor : Team.Model World Letter :=
  ⟨fun w ↦ if w = .a ∨ w = .b then {.b} else ∅, val⟩

/-- Figure 5(b): `w_a` and `w_b` each see only themselves. -/
def ownSuccessor : Team.Model World Letter :=
  ⟨fun w ↦ if w = .a ∨ w = .b then {w} else ∅, val⟩

/-- The formula `◇a ∨ ◇b`. -/
abbrev possAOrPossB : Formula Letter := .disj (.poss (.atom .a)) (.poss (.atom .b))

theorem isIndisputable_sharedSuccessor : IsIndisputable sharedSuccessor.access {.a, .b} := by
  decide

-- Figure 5(a): the state supports the classical `◇a ∨ ◇b`
theorem support_possAOrPossB_sharedSuccessor :
    support sharedSuccessor possAOrPossB {.a, .b} :=
  (support_iff_forall_realize (.disj (.poss (.atom _)) (.poss (.atom _)))).2 <| by
    simp [sharedSuccessor, val]

theorem not_support_poss_a_sharedSuccessor :
    ¬ support sharedSuccessor (.poss (.atom .a)) {.a, .b} := fun h ↦ by
  simpa [sharedSuccessor, val] using (support_iff_forall_realize (.poss (.atom _))).1 h

/-- Figure 5(a): on an indisputable relation a state can support `◇a ∨ ◇b` without `◇a`, and then
it does not support the enriched disjunction. -/
theorem not_support_enrich_sharedSuccessor :
    ¬ support sharedSuccessor possAOrPossB.enrich {.a, .b} := fun h ↦
  not_support_poss_a_sharedSuccessor
    (wideScopeFC (.atom _) (.atom _) isIndisputable_sharedSuccessor h).1

/-- Figure 5(b): the state supports the enriched `[◇a ∨ ◇b]⁺`, each world supporting its own
disjunct. -/
theorem support_enrich_ownSuccessor : support ownSuccessor possAOrPossB.enrich {.a, .b} := by
  refine support_enrich_disj.2 ⟨{.a}, support_enrich_poss.2 ⟨support_poss.2 fun w hw ↦
    ⟨{.a}, ?_, by simp, by simp [Formula.enrich, ownSuccessor, val]⟩, by simp⟩,
    {.b}, support_enrich_poss.2 ⟨support_poss.2 fun w hw ↦
    ⟨{.b}, ?_, by simp, by simp [Formula.enrich, ownSuccessor, val]⟩, by simp⟩, by decide⟩ <;>
  · obtain rfl := Finset.mem_singleton.1 hw
    simp [ownSuccessor]

theorem not_support_poss_a_ownSuccessor :
    ¬ support ownSuccessor (.poss (.atom .a)) {.a, .b} := fun h ↦ by
  simpa [ownSuccessor, val] using (support_iff_forall_realize (.poss (.atom _))).1 h

/-- Figure 5(b): wide-scope free choice fails for the enriched disjunction, so the relation is not
indisputable. -/
theorem not_isIndisputable_ownSuccessor : ¬ IsIndisputable ownSuccessor.access {.a, .b} :=
  fun hR ↦ not_support_poss_a_ownSuccessor
    (wideScopeFC (.atom _) (.atom _) hR support_enrich_ownSuccessor).1

/-! ### The outcome of a permission sentence -/

section Outcome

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

end Outcome

end Aloni2022
