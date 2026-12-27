module

public import Linglib.Semantics.Outcome
public import Mathlib.Tactic.TypeStar

/-!
# Test suites of judgments

A judgment about a sentence in a scenario can be written as a test that a theory passes or not. This
file says what such a test is, how a theory is run against it, and how the judgments of a suite are
sorted by how firmly they are established.

A theory enters as a function from logical forms and scenarios to an `Outcome`, so any theory with a
linking map to `Outcome` can be run, whether or not the library has it. Two things stand between an
outcome and a judgment, and both are left explicit. A `link` says what speakers answer where a
theory yields a given outcome. The logical forms of a sentence are listed, and a `Verdict` says on
which of them the theory passes.

## Main definitions

* `Outcome.Response`, `Outcome.response`: the answers a truth-value task offers, and the link on
  which a gap, or a sentence both verified and falsified, is answered with *neither*.
* `JudgmentTest`: a sentence, a scenario, and what is reported of the one in the other.
* `Tier`: whether a judgment is standard, supported, contested or claimed.
* `JudgmentTest.verdict`: on which logical forms a theory passes a test.
* `JudgmentSuite`: the tests of one phenomenon with their tiers, and the theories to run.
* `JudgmentSuite.report`: the results in words.

## Implementation notes

A tier is a label that people give and revise, with its evidence, in `standing/`. It is no part of
the test. A failed test counts against a theory together with the link and the logical forms. On a
contested judgment a result says which side the theory takes, and is not a mark for or against it.
-/

@[expose] public section

open Bilattice

namespace Outcome

/-- The answers of a truth-value task: completely true, completely false, or neither. -/
inductive Response where
  /-- The sentence is completely true. -/
  | true
  /-- The sentence is completely false. -/
  | false
  /-- The sentence is neither. -/
  | neither
  deriving DecidableEq, Repr, Fintype

/-- The link on which the answer depends on the truth value alone, and is *neither* where the
sentence is not verified and not falsified, or both. -/
def response (o : Outcome) : Response :=
  if o.value = FOUR.T then .true else if o.value = FOUR.F then .false else .neither

end Outcome

/-- How firmly a judgment is established. The criteria are in `standing/README.md`. -/
inductive Tier where
  /-- It is innocuous: nobody on record disputes it, and at least three sources report it or experts
  have confirmed it. -/
  | standard
  /-- There is good evidence for it, an experiment included, and no work on record disputes it. -/
  | supported
  /-- Published works disagree about it. -/
  | contested
  /-- It is reported, and has been neither tested nor disputed. -/
  | claimed
  deriving DecidableEq, Repr, Fintype

/-- What is reported of a sentence in a scenario. -/
inductive Expectation where
  /-- Speakers give one of these answers. -/
  | responds (rs : List Outcome.Response)
  /-- A presupposition of the sentence is not met. -/
  | presuppositionFails
  deriving DecidableEq, Repr

/-- An outcome meets an expectation, given a link from outcomes to answers. -/
def Expectation.Met (link : Outcome → Outcome.Response) (o : Outcome) : Expectation → Prop
  | responds rs => link o ∈ rs
  | presuppositionFails => o.defined = Bool.false

instance (link : Outcome → Outcome.Response) (o : Outcome) :
    (e : Expectation) → Decidable (e.Met link o)
  | .responds rs => inferInstanceAs (Decidable (link o ∈ rs))
  | .presuppositionFails => inferInstanceAs (Decidable (o.defined = Bool.false))

/-- A judgment as a test: a sentence, a scenario, and what is reported of the one in the other. -/
structure JudgmentTest (S C : Type*) where
  /-- The sentence judged. -/
  sentence : S
  /-- The scenario it is judged in. -/
  scenario : C
  /-- What is reported. -/
  expected : Expectation

/-- On which logical forms of its sentence a theory passes a test. -/
inductive Verdict (F : Type*) where
  /-- On every one. -/
  | pass
  /-- Only on these. -/
  | passOn (forms : List F)
  /-- On none. -/
  | fail
  deriving DecidableEq

namespace JudgmentTest

variable {S F C : Type*}

/-- A theory passes a test on a logical form. -/
def Passes (link : Outcome → Outcome.Response) (predict : F → C → Outcome)
    (t : JudgmentTest S C) (f : F) : Prop :=
  t.expected.Met link (predict f t.scenario)

instance (link : Outcome → Outcome.Response) (predict : F → C → Outcome) (t : JudgmentTest S C)
    (f : F) : Decidable (t.Passes link predict f) :=
  inferInstanceAs (Decidable (Expectation.Met _ _ _))

/-- The verdict on a theory, given the logical forms of each sentence. -/
def verdict (link : Outcome → Outcome.Response) (forms : S → List F) (predict : F → C → Outcome)
    (t : JudgmentTest S C) : Verdict F :=
  let fs := (forms t.sentence).filter fun f ↦ t.Passes link predict f
  if fs.length = (forms t.sentence).length then .pass else if fs = [] then .fail else .passOn fs

end JudgmentTest

/-- The judgments about one phenomenon, as tests with their tiers, and the theories to run. -/
structure JudgmentSuite (T J S F C : Type*) where
  /-- The theories, each with a name. -/
  theories : List (T × String)
  /-- The judgments, each in words. -/
  judgments : List (J × String)
  /-- The tier of each judgment. -/
  tier : J → Tier
  /-- The test for each judgment. -/
  test : J → JudgmentTest S C
  /-- The logical forms of each sentence. -/
  forms : S → List F
  /-- A logical form in words, to follow *if*. -/
  describeForm : F → String
  /-- The outcome of a theory for a logical form in a scenario. -/
  predict : T → F → C → Outcome
  /-- What speakers answer where a theory yields an outcome. -/
  link : Outcome → Outcome.Response := Outcome.response

namespace JudgmentSuite

variable {T J S F C : Type*} (I : JudgmentSuite T J S F C)

/-- The verdict on a theory of the suite. -/
def verdict (t : T) (j : J) : Verdict F := (I.test j).verdict I.link I.forms (I.predict t)

/-! ### The report -/

/-- The table of one tier, as Markdown. -/
def table (tier : Tier) (pass fail : String) : String :=
  let js := I.judgments.filter fun j ↦ I.tier j.1 = tier
  let cell (v : Verdict F) : String := match v with
    | .pass => pass
    | .passOn fs => s!"{pass} if {" or ".intercalate (fs.map I.describeForm)}"
    | .fail => fail
  if js.isEmpty then "None yet.\n" else
    "| Judgment | " ++ " | ".intercalate (I.theories.map Prod.snd) ++ " |\n|" ++
      String.join (List.replicate (I.theories.length + 1) "---|") ++ "\n" ++
      String.join (js.map fun (j, n) ↦ s!"| {n} | " ++
        " | ".intercalate (I.theories.map fun (t, _) ↦ cell (I.verdict t j)) ++ " |\n")

/-- The results of running every theory against every judgment, as a Markdown document. -/
def report (title : String) : String :=
  s!"# {title}\n\nGenerated by `scripts/gen_interactions.py`. Do not edit by hand.\n\n" ++
  "The tiers and their evidence are in `standing/`. A tier is a proposal until a person has " ++
  "accepted it.\n\n## Standard judgments\n\nA failure counts against the theory together with its " ++
  "logical forms and the link from outcomes to answers.\n\n" ++ I.table .standard "passes" "fails" ++
  "\n## Supported judgments\n\nThere is an experiment behind each and no work on record disputes " ++
  "it, but it is not innocuous enough to be standard. A failure is evidence against the theory, " ++
  "with the same provisos.\n\n" ++ I.table .supported "passes" "fails" ++
  "\n## Contested judgments\n\nPublished works disagree, so the table says which theories predict " ++
  "the judgment and does not score them.\n\n" ++ I.table .contested "predicts it" "does not" ++
  "\n## Claimed judgments\n\nReported, and neither tested nor disputed.\n\n" ++
  I.table .claimed "predicts it" "does not"

end JudgmentSuite
