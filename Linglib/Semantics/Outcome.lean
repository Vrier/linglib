module

public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.SplitIfs

/-!
# Outcomes of evaluating a sentence

Theories of meaning that do not share a notion of meaning can still be compared by what they say
of one sentence in one situation. An `Outcome` records the answer to three questions: whether the
sentence's presuppositions are met, whether the theory verifies the sentence, and whether it
falsifies it. A sentence may be verified and falsified together, as in a bilateral semantics that
updates with a sentence and with its negation separately, or neither, as where a supervaluation
is undefined. The second case is kept apart from presupposition failure.

A theory is compared by a linking map from its own objects to `Outcome`, built with
`Outcome.ofProps` and stated in the theory's own study.

## Main definitions

* `Outcome`: true, false, both, gap, or presupposition failure.
* `Outcome.ofProps`: the outcome at which three propositions, that a sentence is defined, verified
  and falsified, are answered as they are.
* `Outcome.ofProp`: the outcome of a sentence that is classically true or false.
-/

@[expose] public section

/-- What a theory says of a sentence in a situation. -/
inductive Outcome where
  /-- The sentence is verified and not falsified. -/
  | true
  /-- The sentence is falsified and not verified. -/
  | false
  /-- The sentence is verified and also falsified. -/
  | both
  /-- The sentence is defined, but neither verified nor falsified. -/
  | gap
  /-- A presupposition of the sentence is not met. -/
  | failure
  deriving DecidableEq, Repr

namespace Outcome

variable {d v f : Prop}

open Classical in
/-- The outcome of a sentence that is defined, verified and falsified as the three propositions
say. Where it is not defined, the other two are not consulted. -/
noncomputable def ofProps (defined verified falsified : Prop) : Outcome :=
  if defined then
    if verified then if falsified then both else true
    else if falsified then false else gap
  else failure

/-- The outcome of a sentence that is classically true or false. -/
noncomputable def ofProp (p : Prop) : Outcome := ofProps True p ¬p

theorem ofProps_eq_true (hd : d) (hv : v) (hf : ¬ f) : ofProps d v f = true := by
  simp [ofProps, hd, hv, hf]

theorem ofProps_eq_false (hd : d) (hv : ¬ v) (hf : f) : ofProps d v f = false := by
  simp [ofProps, hd, hv, hf]

theorem ofProps_eq_both (hd : d) (hv : v) (hf : f) : ofProps d v f = both := by
  simp [ofProps, hd, hv, hf]

theorem ofProps_eq_gap (hd : d) (hv : ¬ v) (hf : ¬ f) : ofProps d v f = gap := by
  simp [ofProps, hd, hv, hf]

theorem ofProps_eq_failure (hd : ¬ d) : ofProps d v f = failure := by
  simp [ofProps, hd]

theorem ofProp_eq_true {p : Prop} (h : p) : ofProp p = true :=
  ofProps_eq_true trivial h (not_not_intro h)

theorem ofProp_eq_false {p : Prop} (h : ¬ p) : ofProp p = false :=
  ofProps_eq_false trivial h h

end Outcome
