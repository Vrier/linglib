module

public import Linglib.Data.Examples.AlonsoOvalleMenendezBenito2010
public import Linglib.Data.Examples.Elliott2020
public import Linglib.Data.Examples.ElliottSudo2025
public import Linglib.Data.Examples.Spector2026
public import Linglib.Logic.Trivalent.Connectives
public import Linglib.Semantics.Outcome
public import Linglib.Semantics.Reference.Description

/-!
# Three truth tables for presupposition projection

*The king's son is bald* presupposes that the king has a son. *The king has a son, and the king's
son is bald* does not. What a compound presupposes can be read off a table for *and* and *or* with a
third value for presupposition failure, and there are three classic tables. In Bochvar's the failure
of a part is always a failure of the whole. In Kleene's strong table it is not where the other part
settles the value. In Peters's it is not where a part to the left does.

This file runs the three on four sentences. There are three scenarios, the king has no son, a bald
son, or a son who isn't bald. The tables agree wherever he has a son, and all four sentences
are then true or false as *the king's son is bald* is. Where he has none they say the
following.

| Sentence | Bochvar | Peters | Kleene |
|---|---|---|---|
| *the king has a son, and the king's son is bald* | failure | false | false |
| *the king's son is bald, and the king has a son* | failure | failure | false |
| *the king has no son, or the king's son is bald* | failure | true | true |
| *the king's son is bald, or the king has no son* | failure | failure | true |

A *failure* is a presupposition failure that leaves the sentence neither true nor false. The table
is `Theory.predict`, and `Theory.outcome_eq_predict` derives it from the connectives, for any worlds
where the king has at most one son.

## What decides

Suppose that a compound is acceptable iff it does not presuppose what one of its parts says, here
that there is a son. Four reported judgments then bear on the four sentences, and none of the tables
fits them all (`not_exists_fits`). Bochvar's misses three (`misses_bochvar`). Peters's misses only
the disjunction with the presupposition on the left, which is reported as acceptable
(`misses_peters`). Kleene's misses only the conjunction with the presupposition on the left, which
is reported as unacceptable (`misses_kleene`). Conjunction looks asymmetric and disjunction
symmetric.

## Implementation notes

* The judgments are on sentences of the same form with other words. Two have a pronoun, *it's
  upstairs, or there is no bathroom* and *there is a bathroom and it is upstairs*, and count here
  only if the pronoun presupposes a bathroom as *the bathroom* would. They come from four papers.
* The assumption that links the tables to acceptability is ours. The data file records the
  unacceptable conjunction as redundant, which fits it.
* None of the tables has a study of its own, so they are the library's connectives, `meetWeak` and
  `joinWeak` for Bochvar, `meetMiddle` and `joinMiddle` for Peters, and the lattice operations for
  Kleene. A disjunction with *no son* also stands for the conditional *if the king has a son, the
  king's son is bald*, taken as a material conditional.

## TODO

* Karttunen's and Heim's theories, on which a sentence is tested against a context. Peters's table
  gives their predictions here only if admittance is taken world by world.

## References

* [alonso-ovalle-menendez-benito-2010]
* [bochvar-1938]
* [elliott-2020]
* [elliott-sudo-2025]
* [kleene-1952]
* [peters-1979]
* [spector-2026]
-/

@[expose] public section

namespace PresuppositionProjection

open Bilattice Trivalent

variable {E W : Type*} {Son Bald : W → Set E} {w : W}

/-! ### The scenarios -/

/-- The scenarios for the king's son. -/
inductive Scenario where
  /-- The king has no son. -/
  | noSon
  /-- The king has a son, who is bald. -/
  | bald
  /-- The king has a son, who isn't bald. -/
  | notBald
  deriving DecidableEq, Repr, Fintype

/-- The scenario holds where `S` are the king's sons and `B` the bald. -/
def Scenario.Holds (S B : Set E) : Scenario → Prop
  | noSon => S = ∅
  | bald => ∃ x, S = {x} ∧ x ∈ B
  | notBald => ∃ x, S = {x} ∧ x ∉ B

/-- Every world where the king has at most one son is in exactly one scenario. -/
theorem existsUnique_holds {S : Set E} (hS : S.Subsingleton) (B : Set E) :
    ∃! s : Scenario, s.Holds S B := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · refine ⟨.noSon, rfl, fun s hs ↦ ?_⟩
    cases s with
    | noSon => rfl
    | bald | notBald =>
      obtain ⟨x, hx, _⟩ := hs
      exact absurd hx.symm (Set.singleton_nonempty x).ne_empty
  · by_cases hx : x ∈ B
    · refine ⟨.bald, ⟨x, rfl, hx⟩, fun s hs ↦ ?_⟩
      cases s <;> simp_all [Scenario.Holds]
    · refine ⟨.notBald, ⟨x, rfl, hx⟩, fun s hs ↦ ?_⟩
      cases s <;> simp_all [Scenario.Holds]

/-! ### The theories -/

/-- The sentences compared. -/
inductive Sentence where
  /-- *The king has a son, and the king's son is bald*. -/
  | sonAnd
  /-- *The king's son is bald, and the king has a son*. -/
  | andSon
  /-- *The king has no son, or the king's son is bald*. -/
  | noSonOr
  /-- *The king's son is bald, or the king has no son*. -/
  | orNoSon
  deriving DecidableEq, Repr, Fintype

/-- The theories compared. -/
inductive Theory where
  /-- Failure of a part is failure of the whole. -/
  | bochvar
  /-- Failure of a part is not failure of the whole where a part to its left settles the value. -/
  | peters
  /-- Failure of a part is not failure of the whole where the other part settles the value. -/
  | kleene
  deriving DecidableEq, Repr, Fintype

/-- *The king's son is bald*, undefined where the king has no son. -/
noncomputable def sonIsBald (Son Bald : W → Set E) (w : W) : Trivalent :=
  (Definite.unique fun _ : Unit ↦ Son).toTrivalent (fun x w ↦ x ∈ Bald w) () w

namespace Theory

/-- The conjunction of a theory. -/
def conj : Theory → Trivalent → Trivalent → Trivalent
  | bochvar => meetWeak
  | peters => meetMiddle
  | kleene => (· ⊓ ·)

/-- The disjunction of a theory. -/
def disj : Theory → Trivalent → Trivalent → Trivalent
  | bochvar => joinWeak
  | peters => joinMiddle
  | kleene => (· ⊔ ·)

/-- The value of a sentence, given the values of *the king has a son* and *the king's son is
bald*. -/
def value (t : Theory) (son bald : Trivalent) : Sentence → Trivalent
  | .sonAnd => t.conj son bald
  | .andSon => t.conj bald son
  | .noSonOr => t.disj sonᶜ bald
  | .orNoSon => t.disj bald sonᶜ

open Classical in
/-- The outcome of a sentence at a world by a theory. -/
noncomputable def outcome (Son Bald : W → Set E) (w : W) (t : Theory) (φ : Sentence) : Outcome :=
  .ofPresup (t.value (.ofProp (Son w).Nonempty) (sonIsBald Son Bald w) φ)

/-- The outcome that a theory predicts for a sentence in a scenario. That this is what the
connectives yield is `outcome_eq_predict`. -/
def predict : Theory → Sentence → Scenario → Outcome
  | _, _, .bald => .true
  | _, _, .notBald => .false
  | bochvar, _, .noSon | peters, .andSon, .noSon | peters, .orNoSon, .noSon => .failure FOUR.U
  | _, .sonAnd, .noSon | _, .andSon, .noSon => .false
  | _, .noSonOr, .noSon | _, .orNoSon, .noSon => .true

/-- The outcome by a theory depends only on the scenario that the world is in, and is the one in the
table. -/
theorem outcome_eq_predict {s : Scenario} (h : s.Holds (Son w) (Bald w)) (t : Theory)
    (φ : Sentence) : t.outcome Son Bald w φ = t.predict φ s := by
  classical
  cases s with
  | noSon =>
    have hS : Son w = ∅ := h
    have hb : sonIsBald Son Bald w = .undefined :=
      Definite.toTrivalent_eq_undefined_iff.2 fun hd ↦ by
        obtain ⟨x, hx, _⟩ := Definite.unique_dom.1 hd
        simp [hS] at hx
    rw [outcome, hb, ofProp_eq_false_iff.2 (by simp [hS])]
    revert t φ
    decide
  | bald =>
    obtain ⟨x, hS, hx⟩ := h
    have hb : sonIsBald Son Bald w = .true :=
      Definite.toTrivalent_eq_true_iff.2 ⟨x, mem_iota_iff_eq_singleton.2 hS, hx⟩
    rw [outcome, hb, ofProp_eq_true_iff.2 (by simp [hS])]
    revert t φ
    decide
  | notBald =>
    obtain ⟨x, hS, hx⟩ := h
    have hb : sonIsBald Son Bald w = .false :=
      Definite.toTrivalent_eq_false_iff.2 ⟨x, mem_iota_iff_eq_singleton.2 hS, hx⟩
    rw [outcome, hb, ofProp_eq_true_iff.2 (by simp [hS])]
    revert t φ
    decide

/-! ### The judgments -/

/-- A sentence presupposes that there is a son where a theory has it fail without one. -/
def Presupposes (t : Theory) (φ : Sentence) : Prop := (t.predict φ .noSon).defined = Bool.false

instance (t : Theory) (φ : Sentence) : Decidable (t.Presupposes φ) :=
  inferInstanceAs (Decidable (_ = _))

/-- The reported sentence of the same form. -/
def reported : Sentence → Datum
  | .sonAnd => Spector2026.Examples.ex_47a
  | .andSon => AlonsoOvalleMenendezBenito2010.Examples.ex_45b
  | .noSonOr => Elliott2020.Examples.ex_8a
  | .orNoSon => ElliottSudo2025.Examples.ex_63

/-- A theory fits the judgment on a form if the reported sentence is acceptable exactly where the
theory has the form not presuppose what one of its parts says. -/
def Fits (t : Theory) (φ : Sentence) : Prop :=
  (reported φ).judgment = .acceptable ↔ ¬ t.Presupposes φ

instance (t : Theory) (φ : Sentence) : Decidable (t.Fits φ) := inferInstanceAs (Decidable (_ ↔ _))

theorem misses_bochvar : ∀ φ, ¬ bochvar.Fits φ ↔ φ ≠ .andSon := by decide

theorem misses_peters : ∀ φ, ¬ peters.Fits φ ↔ φ = .orNoSon := by decide

theorem misses_kleene : ∀ φ, ¬ kleene.Fits φ ↔ φ = .andSon := by decide

/-- None of the three tables fits all four judgments. -/
theorem not_exists_fits : ¬ ∃ t : Theory, ∀ φ, t.Fits φ := by decide

/-- Peters's conjunction with Kleene's disjunction fits them all. -/
theorem fits_mixed : (∀ φ ∈ [Sentence.sonAnd, .andSon], peters.Fits φ) ∧
    ∀ φ ∈ [Sentence.noSonOr, .orNoSon], kleene.Fits φ := by
  decide

end Theory

end PresuppositionProjection
