module

public import Linglib.Semantics.Outcome
public import Mathlib.Tactic.TypeStar

/-!
# Interactions between theories and added assumptions

A theory is seldom tested alone. It is combined with further assumptions, such as a pragmatic
strengthening or a view of how speakers treat a truth-value gap, and what the combination predicts
can be hard to foresee: an assumption made for one theory may do nothing in another, or turn it into
a third. This file searches for such interactions.

An `Interaction` holds the table of a comparison, that is, the outcome of each theory in each
scenario, with a list of assumptions that may be added and the results of an experiment. An
`Addition` acts on the outcome in a scenario. As the table is finite, every question asked of it here
is decided by computation.

## Main definitions

* `Outcome.exhaust`, `Outcome.exhaustAgainst`, `Outcome.resolveGap`, `Outcome.ignoreFailure`,
  `Outcome.failureAsFalse`: assumptions that can be added to a theory, as operations on outcomes.
* `Interaction.NoEffect`: an addition changes nothing in a theory.
* `Interaction.Coincide`: two theories, each with its additions, have the same table.
* `Interaction.verdict`: whether a table fits the experiment under every link from outcomes to
  ratings that follows the truth order, under some link only, or under none.
* `Interaction.report`: what the search finds, in words.

## Implementation notes

The findings are about the table. They carry over to the models of the theories where the table is
proved from the models, and where the addition acts on outcomes in the models too. An addition that
changes how a sentence is composed is not covered.

At most two additions are combined, in the order given.

## References

* [elliott-2023]
* [champollion-bumford-henderson-2019]
* [bochvar-1938]
-/

@[expose] public section

open Bilattice

namespace Outcome

/-! ### Assumptions that act on outcomes -/

/-- The outcome with the given answers to whether the sentence is verified, falsified and
defined. -/
def ofBools (verified falsified defined : Bool) : Outcome :=
  ⟨Product.mk verified falsified, defined⟩

/-- Whether the sentence is verified. -/
def verified (o : Outcome) : Bool := o.value.1

/-- Whether the sentence is falsified. -/
def falsified (o : Outcome) : Bool := o.value.2

/-- The sentence and its negation are each asserted exhaustively against the other
([elliott-2023]): what verifies both verifies neither. -/
def exhaust (o : Outcome) : Outcome :=
  ofBools (o.verified && !o.falsified) (o.falsified && !o.verified) o.defined

/-- The sentence is asserted exhaustively against an alternative, which is true or not. -/
def exhaustAgainst (alternative : Bool) (o : Outcome) : Outcome :=
  ofBools (o.verified && !alternative) (alternative && !o.verified) o.defined

/-- A gap is judged true, or false, as the question under discussion has it
([champollion-bumford-henderson-2019]). -/
def resolveGap (asTrue : Bool) (o : Outcome) : Outcome :=
  if o.verified || o.falsified then o else ofBools asTrue (!asTrue) o.defined

/-- Presupposition failure does not show in the judgment. -/
def ignoreFailure (o : Outcome) : Outcome := ⟨o.value, Bool.true⟩

/-- A sentence whose presupposition is not met is judged false, as by Bochvar's assertion operator
([bochvar-1938]). -/
def failureAsFalse (o : Outcome) : Outcome := if o.defined then o else false

/-- The value of the first outcome is below that of the second in the truth order. -/
def Below (o o' : Outcome) : Prop := o.value ≤ o'.value ∧ o.value ≠ o'.value

instance : DecidableRel Below := fun o o' ↦
  decidable_of_iff ((o.verified ≤ o'.verified ∧ o'.falsified ≤ o.falsified) ∧ o.value ≠ o'.value)
    Iff.rfl

/-- The outcome in words. -/
def describe (o : Outcome) : String :=
  (match o.verified, o.falsified with
    | .true, .false => "true"
    | .false, .true => "false"
    | .true, .true => "both"
    | .false, .false => "gap") ++ if o.defined then "" else " with failure"

end Outcome

/-- An assumption that may be added to a theory. -/
structure Addition (T S : Type*) where
  /-- The assumption in words. -/
  name : String
  /-- Where it comes from. -/
  source : String
  /-- What it does to the outcome in a scenario. -/
  act : S → Outcome → Outcome
  /-- The theories it can be added to. -/
  appliesTo : List T
  /-- The theories for which the literature suggests it. -/
  suggestedFor : List T := []

/-- The table of a comparison, with the assumptions that may be added and an experiment. -/
structure Interaction (T S : Type*) where
  /-- The theories, each with a name. -/
  theories : List (T × String)
  /-- The scenarios, each with a name. -/
  scenarios : List (S × String)
  /-- The outcome of a theory in a scenario. -/
  predict : T → S → Outcome
  /-- The assumptions that may be added. -/
  additions : List (Addition T S)
  /-- The experiment, in words. -/
  experiment : String
  /-- The scenarios that the experiment tested. -/
  tested : List S
  /-- The pairs of scenarios of which the second was rated significantly above the first. -/
  ratedAbove : List (S × S)

namespace Interaction

variable {T S : Type*} (I : Interaction T S)

/-- The table of a theory with some additions, in order. -/
def table (t : T) (as : List (Addition T S)) (s : S) : Outcome :=
  as.foldl (fun o a ↦ a.act s o) (I.predict t s)

/-- Two theories with their additions have the same outcome in every scenario. -/
def Coincide (t : T) (as : List (Addition T S)) (t' : T) (as' : List (Addition T S)) : Prop :=
  ∀ s ∈ I.scenarios.map Prod.fst, I.table t as s = I.table t' as' s

instance (t : T) (as : List (Addition T S)) (t' : T) (as' : List (Addition T S)) :
    Decidable (I.Coincide t as t' as') :=
  inferInstanceAs (Decidable (∀ s ∈ I.scenarios.map Prod.fst, _))

/-- An addition changes no outcome of a theory. -/
abbrev NoEffect (t : T) (a : Addition T S) : Prop := I.Coincide t [a] t []

/-! ### Fit with the experiment -/

/-- Whether a table fits an experiment, given a link from outcomes to ratings. -/
inductive Verdict where
  /-- It fits under every link by the value alone that follows the truth order. -/
  | everyLink
  /-- It fits under some link, but not under all of those. Such a link rates the second outcome of
  each pair above the first, which the truth order does not say. -/
  | someLink (needed : List (Outcome × Outcome))
  /-- It fits under no link. -/
  | noLink
  deriving DecidableEq

/-- The pairs of outcomes of which a link must rate the second above the first. -/
def demands (t : T) (as : List (Addition T S)) : List (Outcome × Outcome) :=
  (I.ratedAbove.map fun p ↦ (I.table t as p.1, I.table t as p.2)).dedup

/-- The outcomes that can be reached from `o` by at most `n` demands. -/
def reach (demands : List (Outcome × Outcome)) : ℕ → Outcome → List Outcome
  | 0, _ => []
  | n + 1, o =>
    let next := (demands.filter (·.1 = o)).map Prod.snd
    (next ++ next.flatMap (reach demands n)).dedup

/-- Whether a table fits the experiment. It fits under some link iff the demands contain no cycle. -/
def verdict (t : T) (as : List (Addition T S)) : Verdict :=
  let d := I.demands t as
  if d.any fun p ↦ p.1 ∈ reach d d.length p.1 then .noLink
  else match d.filter fun p ↦ ¬ p.1.Below p.2 with
    | [] => .everyLink
    | ps => .someLink ps

/-! ### The search -/

/-- The single additions that apply to a theory and change it. -/
def effective [DecidableEq T] (t : T) : List (Addition T S) :=
  I.additions.filter fun a ↦ t ∈ a.appliesTo ∧ ¬ I.NoEffect t a

/-- The combinations of one or two additions to a theory in which each one changes something. -/
def combinations [DecidableEq T] (t : T) : List (List (Addition T S)) :=
  (I.effective t).map ([·]) ++ (I.effective t).flatMap fun a ↦
    ((I.additions.filter fun b ↦ t ∈ b.appliesTo ∧ b.name ≠ a.name ∧
      ¬ I.Coincide t [a, b] t [a]).map ([a, ·]))

/-! ### The report -/

/-- The name of a theory with its additions. -/
def nameOf (n : String) (as : List (Addition T S)) : String :=
  as.foldl (fun s a ↦ s ++ " + " ++ a.name) n

/-- A verdict in words. -/
def Verdict.describe : Verdict → String
  | .everyLink => "fits"
  | .noLink => "cannot fit, however outcomes are linked to ratings"
  | .someLink ps => "fits only if " ++ " and ".intercalate
      (ps.map fun p ↦ s!"\"{p.2.describe}\" is rated above \"{p.1.describe}\"")

/-- A section of the report, with a line where the search found nothing. -/
def reportSection (title intro : String) (findings : List String) : String :=
  s!"## {title}\n\n{intro}\n\n" ++
    (if findings = [] then "Nothing found.\n" else
      String.join (findings.map fun f ↦ s!"- {f}\n")) ++ "\n"

/-- What the search finds, as a Markdown document. -/
def report [DecidableEq T] [DecidableEq S] (title : String) : String :=
  let suggested t (a : Addition T S) : Bool := t ∈ a.suggestedFor
  let idle := I.theories.flatMap fun (t, n) ↦
    (I.additions.filter fun a ↦ suggested t a ∧ I.NoEffect t a).map fun a ↦
      s!"**{n}**: \"{a.name}\" changes nothing. Suggested in {a.source}."
  let plain := I.theories.map fun (t, n) ↦ (t, n, ([] : List (Addition T S)))
  let single := I.theories.flatMap fun (t, n) ↦ (I.effective t).map fun a ↦ (t, n, [a])
  let all : List (T × String × List (Addition T S)) := plain ++ single
  let classes := (all.zipIdx.filter fun (x, i) ↦
      (all.take i).all fun y ↦ ¬ I.Coincide x.1 x.2.2 y.1 y.2.2).map fun (x, _) ↦
    all.filter fun y ↦ I.Coincide x.1 x.2.2 y.1 y.2.2
  let shared := classes.filter fun c ↦ 1 < (c.map (·.1)).dedup.length
  let inWords (c : List (T × String × List (Addition T S))) := " = ".intercalate (c.map fun (_, n, as) ↦ s!"**{nameOf n as}**")
  let same := (shared.filter fun c ↦ c.any (·.2.2.isEmpty)).map inWords
  let both := (shared.filter fun c ↦ c.all (!·.2.2.isEmpty)).map inWords
  let fit := I.theories.map fun (t, n) ↦ s!"**{n}** {(I.verdict t []).describe}."
  let flips := single.filterMap fun (t, n, as) ↦
    let before := I.verdict t []
    let after := I.verdict t as
    if before = after then none
    else some s!"**{nameOf n as}** {after.describe}. Without the addition it {before.describe}."
  let stuck := I.theories.filterMap fun (t, n) ↦
    if I.verdict t [] ≠ .everyLink ∧ (I.combinations t).all (I.verdict t · ≠ .everyLink) then
      some s!"**{n}**" else none
  let untested := I.scenarios.filterMap fun (s, n) ↦
    if s ∈ I.tested then none else
      let outcomes := (I.theories.map fun (t, _) ↦ (I.predict t s).describe).dedup
      some s!"**{n}**: the theories say {" / ".intercalate outcomes}."
  let left := I.theories.filter fun (t, _) ↦ I.verdict t [] = .everyLink
  let undecided := left.zipIdx.flatMap fun (x, i) ↦ left.zipIdx.filterMap fun (y, j) ↦
    if i < j then
      let ss := I.scenarios.filter fun (s, _) ↦ I.predict x.1 s ≠ I.predict y.1 s
      some <| if ss = [] then s!"**{x.2}** and **{y.2}** agree in every scenario." else
        s!"**{x.2}** and **{y.2}** differ in: " ++ ", ".intercalate (ss.map fun (s, n) ↦
          s!"{n} ({(I.predict x.1 s).describe} / {(I.predict y.1 s).describe})") ++ "."
    else none
  s!"# {title}\n\nGenerated by `scripts/gen_interactions.py`. Do not edit by hand.\n\n" ++
  reportSection "Suggested, but without effect"
    "An assumption that the literature suggests for a theory and that changes none of its outcomes."
    idle ++
  reportSection "One theory becomes another"
    "Those on one line have the same outcome in every scenario, so this sentence cannot tell them apart."
    same ++
  reportSection "Theories meet once something is added"
    "With one addition each, these have the same outcomes, and no listed theory has them by itself."
    both ++
  reportSection "Fit with the experiment"
    s!"{I.experiment} A theory fits without further ado if it does so whenever ratings follow the truth order, \"false\" below \"gap\" and \"both\", and those below \"true\"."
    fit ++
  reportSection "Additions that change the fit" "One addition at a time." flips ++
  reportSection "Not repaired" "No listed addition, or pair of them, makes these theories fit." stuck ++
  reportSection "Still undecided" "Theories that fit as they are, and where they differ." undecided ++
  reportSection "Untested scenarios" "Scenarios that the experiment did not include." untested

end Interaction
