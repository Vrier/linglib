module

public import Linglib.Logic.Trivalent.Four

/-!
# Outcomes of evaluating a sentence

Theories of meaning that do not share a notion of meaning can still be compared by what they say
of one sentence in one situation. An `Outcome` records the answer to three questions: whether the
sentence's presuppositions are met, whether the theory verifies the sentence, and whether it
falsifies it. The last two are one of Belnap's four values. A sentence may be verified and falsified
together, as in a bilateral semantics that updates with a sentence and with its negation separately,
or neither, as where a supervaluation is undefined.

Presupposition failure is recorded beside the value and does not replace it, since some theories
give a sentence a truth value whether or not its presuppositions are met.

A theory is compared by a linking map from its own objects to `Outcome`, built with
`Outcome.ofProps` and stated beside the comparison that uses it.

## Main definitions

* `Outcome`: one of the four values, and whether the presuppositions are met.
* `Outcome.true`, `Outcome.false`, `Outcome.both`, `Outcome.gap`: the outcomes where they are.
* `Outcome.failure`: the outcomes where they are not.
* `Outcome.ofProps`: the outcome at which three propositions, that a sentence is defined, verified
  and falsified, are answered as they are.
* `Outcome.ofProp`: the outcome of a sentence that is classically true or false.
* `Outcome.ofPresup`: the outcome of a trivalent value whose third value is presupposition failure.
-/

@[expose] public section

open Bilattice

/-- What a theory says of a sentence in a situation. -/
structure Outcome where
  /-- Whether the sentence is verified and whether it is falsified. -/
  value : FOUR
  /-- Whether the presuppositions of the sentence are met. -/
  defined : Bool
  deriving DecidableEq

namespace Outcome

/-- The sentence is verified and not falsified. -/
def true : Outcome := ⟨FOUR.T, Bool.true⟩

/-- The sentence is falsified and not verified. -/
def false : Outcome := ⟨FOUR.F, Bool.true⟩

/-- The sentence is verified and also falsified. -/
def both : Outcome := ⟨FOUR.I, Bool.true⟩

/-- The sentence is defined, but neither verified nor falsified. -/
def gap : Outcome := ⟨FOUR.U, Bool.true⟩

/-- A presupposition of the sentence is not met, and its value is `x`. -/
def failure (x : FOUR) : Outcome := ⟨x, Bool.false⟩

variable {d v f : Prop}

open Classical in
/-- The outcome of a sentence that is defined, verified and falsified as the three propositions
say. -/
noncomputable def ofProps (defined verified falsified : Prop) : Outcome :=
  ⟨Product.mk (decide verified) (decide falsified), decide defined⟩

/-- The outcome of a sentence that is classically true or false. -/
noncomputable def ofProp (p : Prop) : Outcome := ofProps True p ¬p

theorem ofProps_eq_true (hd : d) (hv : v) (hf : ¬ f) : ofProps d v f = true := by
  simp [ofProps, true, FOUR.T, hd, hv, hf]

theorem ofProps_eq_false (hd : d) (hv : ¬ v) (hf : f) : ofProps d v f = false := by
  simp [ofProps, false, FOUR.F, hd, hv, hf]

theorem ofProps_eq_both (hd : d) (hv : v) (hf : f) : ofProps d v f = both := by
  simp [ofProps, both, FOUR.I, hd, hv, hf]

theorem ofProps_eq_gap (hd : d) (hv : ¬ v) (hf : ¬ f) : ofProps d v f = gap := by
  simp [ofProps, gap, FOUR.U, hd, hv, hf]

theorem ofProp_eq_true {p : Prop} (h : p) : ofProp p = true :=
  ofProps_eq_true trivial h (not_not_intro h)

theorem ofProp_eq_false {p : Prop} (h : ¬ p) : ofProp p = false :=
  ofProps_eq_false trivial h h

/-- The outcome of a trivalent value whose third value is presupposition failure. -/
def ofPresup : Trivalent → Outcome
  | .true => true
  | .false => false
  | .undefined => failure FOUR.U

end Outcome
