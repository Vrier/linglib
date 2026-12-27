module

public import Linglib.Data.Examples.BeaverKrahmer2001
public import Linglib.Semantics.Outcome
public import Linglib.Semantics.Reference.Description

/-!
# Two theories of definite descriptions

*The king of France is bald* is false on Russell's theory if France has no king, since it asserts
that there is exactly one. On Strawson's it is neither true nor false, since it presupposes that
there is. This file runs the two on the sentence and its negation. There are four scenarios, no
king, one who is bald, one who isn't, or several kings, and every world is in exactly one.

The third column is Strawson's theory with an assertion operator, due to Bochvar, which makes a
clause false where its presupposition fails.

| *the king is bald* | Russell | Strawson | Strawson, with assertion |
|---|---|---|---|
| no king, or several | false | failure | false |
| one, bald | true | true | true |
| one, not bald | false | false | false |

| *the king isn't bald*, negation above the definite | Russell | Strawson | Strawson, with assertion |
|---|---|---|---|
| no king, or several | true | failure | true |
| one, bald | false | false | false |
| one, not bald | true | true | true |

| *the king isn't bald*, the definite above negation | Russell | Strawson | Strawson, with assertion |
|---|---|---|---|
| no king, or several | false | failure | false |
| one, bald | false | false | false |
| one, not bald | true | true | true |

A *failure* is a presupposition failure that leaves the sentence neither true nor false. The tables
are `Theory.predict`, and `Theory.outcome_eq_predict` derives them from the definitions, for any
worlds and individuals.

## What decides

* The two theories part only where there is no king, or several, and there they part on all three
  forms (`separates_russell_strawson_iff`).
* *The king of France is not bald, since there is no king of France* is reported as acceptable. It
  needs the negated sentence to be true without a king. Russell gives that with negation above the
  definite, and Strawson's theory alone on neither form (`denial_iff`).
* Strawson's theory with the assertion operator is Russell's theory again, on every form and in
  every model (`outcome_strawsonAssert`). So the denial tells against Strawson only if there is no
  such operator, or no accommodation that amounts to one. What then distinguishes the two is where
  the operator is absent, and whether *the king is bald* is false or neither is a case to test.
  Linglib has no judgment on it.

## Implementation notes

Neither Russell nor Strawson has a study file, so the theories are read off the library's own
definitions: Russell's is the quantifier `Quantifier.Det.the`, and Strawson's is predication of the
uniqueness definite `Definite.unique`, undefined where there is no unique king.

## References

* [beaver-krahmer-2001]
* [bochvar-1938]
* [russell-1905]
* [strawson-1950]
-/

@[expose] public section

namespace DefiniteDescriptions

open Bilattice

variable {E W : Type*} {King Bald : W → Set E} {w : W}

/-! ### The scenarios -/

/-- The scenarios for a definite description. -/
inductive Scenario where
  /-- There is no king. -/
  | noKing
  /-- There is one king, who is bald. -/
  | bald
  /-- There is one king, who isn't bald. -/
  | notBald
  /-- There are several kings. -/
  | several
  deriving DecidableEq, Repr, Fintype

/-- The scenario holds where `K` are the kings and `B` the bald. -/
def Scenario.Holds (K B : Set E) : Scenario → Prop
  | noKing => K = ∅
  | bald => ∃ x, K = {x} ∧ x ∈ B
  | notBald => ∃ x, K = {x} ∧ x ∉ B
  | several => K.Nontrivial

/-- Every world is in exactly one scenario. -/
theorem existsUnique_holds (K B : Set E) : ∃! s : Scenario, s.Holds K B := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨.noKing, rfl, fun s hs ↦ ?_⟩
    cases s with
    | noKing => rfl
    | bald | notBald =>
      obtain ⟨x, hx, _⟩ := hs
      exact absurd hx.symm (Set.singleton_nonempty x).ne_empty
    | several => exact absurd hs Set.not_nontrivial_empty
  · rcases K.subsingleton_or_nontrivial with h | h
    · obtain ⟨x, rfl⟩ := h.eq_empty_or_singleton.resolve_left hne.ne_empty
      by_cases hx : x ∈ B
      · refine ⟨.bald, ⟨x, rfl, hx⟩, fun s hs ↦ ?_⟩
        cases s <;> simp_all [Scenario.Holds]
      · refine ⟨.notBald, ⟨x, rfl, hx⟩, fun s hs ↦ ?_⟩
        cases s <;> simp_all [Scenario.Holds]
    · refine ⟨.several, h, fun s hs ↦ ?_⟩
      cases s with
      | noKing => exact absurd hs hne.ne_empty
      | bald | notBald =>
        obtain ⟨x, rfl, _⟩ := hs
        exact absurd h Set.not_nontrivial_singleton
      | several => rfl

/-! ### The theories -/

/-- The logical forms compared. The last two are both forms of the negated sentence. -/
inductive Form where
  /-- *The king is bald*. -/
  | plain
  /-- *The king isn't bald*, with negation above the definite. -/
  | negDef
  /-- *The king isn't bald*, with the definite above negation. -/
  | defNeg
  deriving DecidableEq, Repr, Fintype

/-- The theories compared. -/
inductive Theory where
  /-- Existence and uniqueness are asserted. -/
  | russell
  /-- Existence and uniqueness are presupposed. -/
  | strawson
  /-- They are presupposed, and an assertion operator applies to the clause of the definite. -/
  | strawsonAssert
  deriving DecidableEq, Repr, Fintype

/-- *The king is bald* on Strawson's theory, undefined where there is no unique king. -/
noncomputable def presup (King Bald : W → Set E) (w : W) : Trivalent :=
  (Definite.unique fun _ : Unit ↦ King).toTrivalent (fun x w ↦ x ∈ Bald w) () w

namespace Theory

open Classical in
/-- The outcome of a logical form at a world by a theory. -/
noncomputable def outcome (King Bald : W → Set E) (w : W) : Theory → Form → Outcome
  | russell, .plain => .ofProp (Quantifier.Det.the (King w) (Bald w))
  | russell, .negDef => .ofProp (¬ Quantifier.Det.the (King w) (Bald w))
  | russell, .defNeg => .ofProp (Quantifier.Det.the (King w) (Bald w)ᶜ)
  | strawson, .plain => .ofPresup (presup King Bald w)
  | strawson, .negDef => .ofPresup (presup King Bald w)ᶜ
  | strawson, .defNeg => .ofPresup (presup King (fun w ↦ (Bald w)ᶜ) w)
  | strawsonAssert, .plain => .ofPresup (.ofProp (presup King Bald w = .true))
  | strawsonAssert, .negDef => .ofPresup (.ofProp (presup King Bald w = .true))ᶜ
  | strawsonAssert, .defNeg =>
    .ofPresup (.ofProp (presup King (fun w ↦ (Bald w)ᶜ) w = .true))

/-- The outcome that a theory predicts for a logical form in a scenario. That this is what the
definitions yield is `outcome_eq_predict`. -/
def predict : Theory → Form → Scenario → Outcome
  | _, .plain, .bald | _, .negDef, .notBald | _, .defNeg, .notBald => .true
  | _, .plain, .notBald | _, .negDef, .bald | _, .defNeg, .bald => .false
  | strawson, _, _ => .failure FOUR.U
  | _, .negDef, _ => .true
  | _, _, _ => .false

theorem presup_eq_true_iff : presup King Bald w = .true ↔ Quantifier.Det.the (King w) (Bald w) := by
  rw [presup, Definite.toTrivalent_eq_true_iff, Quantifier.Det.the_iff_exists_mem_iota]
  rfl

/-- Strawson's theory with the assertion operator is Russell's theory. -/
theorem outcome_strawsonAssert (φ : Form) :
    strawsonAssert.outcome King Bald w φ = russell.outcome King Bald w φ := by
  have key (P : Prop) [Decidable P] : Outcome.ofPresup (.ofProp P) = .ofProp P := by
    by_cases h : P <;> simp [h, Outcome.ofPresup, Outcome.ofProp_eq_true, Outcome.ofProp_eq_false]
  have key' (P : Prop) [Decidable P] : Outcome.ofPresup (.ofProp P)ᶜ = .ofProp (¬ P) := by
    by_cases h : P <;> simp [h, Outcome.ofPresup, Outcome.ofProp_eq_true, Outcome.ofProp_eq_false]
  cases φ <;> simp only [outcome, key, key', presup_eq_true_iff]

theorem presup_eq_undefined (h : ¬ ∃! x, x ∈ King w) : presup King Bald w = .undefined :=
  Definite.toTrivalent_eq_undefined_iff.2 h

theorem presup_eq_false {x : E} (h : King w = {x}) (hx : x ∉ Bald w) :
    presup King Bald w = .false :=
  Definite.toTrivalent_eq_false_iff.2 ⟨x, mem_iota_iff_eq_singleton.2 h, hx⟩

theorem the_of_eq_singleton {K B : Set E} {x : E} (h : K = {x}) :
    Quantifier.Det.the K B ↔ x ∈ B := by
  subst h
  simp [Quantifier.Det.the_iff]

/-- The outcome by a theory depends only on the scenario that the world is in, and is the one in the
tables. -/
theorem outcome_eq_predict {s : Scenario} (h : s.Holds (King w) (Bald w)) (t : Theory)
    (φ : Form) : t.outcome King Bald w φ = t.predict φ s := by
  have hempty (hK : ¬ ∃! x, x ∈ King w) (B : Set E) : ¬ Quantifier.Det.the (King w) B :=
    fun h ↦ hK (Quantifier.Det.the_iff.1 h).1
  have key (hK : ¬ ∃! x, x ∈ King w) (hs : s = .noKing ∨ s = .several) :
      t.outcome King Bald w φ = t.predict φ s := by
    have h₁ := hempty hK (Bald w)
    have h₂ := hempty hK (Bald w)ᶜ
    cases t
    case strawsonAssert =>
      rw [outcome_strawsonAssert]
      rcases hs with rfl | rfl <;> cases φ <;>
        simp [outcome, predict, h₁, h₂, Outcome.ofProp_eq_true, Outcome.ofProp_eq_false]
    all_goals
      rcases hs with rfl | rfl <;> cases φ <;>
        simp [outcome, predict, h₁, h₂, presup_eq_undefined hK, Outcome.ofPresup,
          Outcome.ofProp_eq_true, Outcome.ofProp_eq_false]
  cases s with
  | noKing => exact key (by rw [show King w = ∅ from h]; simp) (.inl rfl)
  | several =>
    refine key (fun ⟨x, _, hu⟩ ↦ ?_) (.inr rfl)
    obtain ⟨a, ha, b, hb, hab⟩ := h
    exact hab ((hu a ha).trans (hu b hb).symm)
  | bald =>
    obtain ⟨x, hK, hx⟩ := h
    have h₁ := (the_of_eq_singleton (B := Bald w) hK).2 hx
    have h₂ : ¬ Quantifier.Det.the (King w) (Bald w)ᶜ :=
      fun h ↦ (the_of_eq_singleton hK).1 h hx
    have h₃ : presup King (fun w ↦ (Bald w)ᶜ) w = .false := presup_eq_false hK (not_not_intro hx)
    cases t
    case strawsonAssert =>
      rw [outcome_strawsonAssert]
      cases φ <;> simp [outcome, predict, h₁, h₂, Outcome.ofProp_eq_true, Outcome.ofProp_eq_false]
    all_goals
      cases φ <;> simp [outcome, predict, h₁, h₂, h₃, presup_eq_true_iff.2 h₁, Outcome.ofPresup,
        Outcome.ofProp_eq_true, Outcome.ofProp_eq_false]
  | notBald =>
    obtain ⟨x, hK, hx⟩ := h
    have h₁ : ¬ Quantifier.Det.the (King w) (Bald w) := fun h ↦ hx ((the_of_eq_singleton hK).1 h)
    have h₂ := (the_of_eq_singleton (B := (Bald w)ᶜ) hK).2 hx
    have h₃ : presup King (fun w ↦ (Bald w)ᶜ) w = .true := presup_eq_true_iff.2 h₂
    cases t
    case strawsonAssert =>
      rw [outcome_strawsonAssert]
      cases φ <;> simp [outcome, predict, h₁, h₂, Outcome.ofProp_eq_true, Outcome.ofProp_eq_false]
    all_goals
      cases φ <;> simp [outcome, predict, h₁, h₂, h₃, presup_eq_false hK hx, Outcome.ofPresup,
        Outcome.ofProp_eq_true, Outcome.ofProp_eq_false]

/-! ### Where the theories part -/

/-- Russell's and Strawson's theories differ exactly where there is no king or several, whatever the
form. -/
theorem separates_russell_strawson_iff : ∀ φ s,
    russell.predict φ s ≠ strawson.predict φ s ↔ s = .noKing ∨ s = .several := by
  decide

end Theory

open BeaverKrahmer2001.Examples in
/-- *The king of France is not bald, since there is no king of France* is reported as acceptable. A
theory makes the negated sentence true without a king, on one of its forms, iff it is not Strawson's
without the assertion operator. -/
theorem denial_iff (t : Theory) :
    ex_27.judgment = .acceptable ∧
      ((t.predict .negDef .noKing = .true ∨ t.predict .defNeg .noKing = .true) ↔
        t ≠ .strawson) := by
  revert t
  decide

end DefiniteDescriptions
