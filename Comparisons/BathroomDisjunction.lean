module

public import Linglib.Data.Examples.ElliottSudo2025
public import Studies.AbneyKeshet2025
public import Studies.Chatain2025
public import Studies.Elliott2023
public import Studies.Hofmann2025

/-!
# Four theories of bathroom disjunctions

*Either there isn't a bathroom, or it is upstairs* is analyzed in four studies, which differ in what
they count as a meaning. Each study maps its own analysis to an `Outcome` at a world, and this file
runs the four on the same scenarios. A scenario says how many bathrooms there are, none, one or
several, and whether all, some or none of them are upstairs. There are six, and every world is in
exactly one.

| Scenario | Hofmann | Elliott, plain | Elliott, exhaustive | Abney and Keshet | Chatain |
|---|---|---|---|---|---|
| no bathroom | true | true | true | true | true |
| one, upstairs | true | true | true | true | true |
| one, elsewhere | false | false | false | false | false |
| several, all upstairs | true | true | true | failure | true |
| several, some upstairs | true | both | gap | failure | gap |
| several, none upstairs | false | false | false | failure | false |

The table is `Theory.predict`, and `Theory.outcome_eq_predict` derives it from the models of the
studies, over any worlds and individuals. The theories therefore agree wherever there is at most one
bathroom. Abney and Keshet differ from the rest wherever there are several, and the rest differ from
one another only where some bathrooms are upstairs and others are not.

Exhaustive assertion is shown here at the question that distinguishes every world. There Elliott and
Chatain agree in every scenario, so no judgment on this sentence, in a single scenario, separates
them. At a coarser question Elliott's outcome in the mixed scenario can become true or false, and
in the other scenarios it does not change.

## The judgments that decide

* *Either Sue didn't buy a sage plant, or she bought eight others along with it* is a scenario with
  several plants, each bought along with eight others. That it is acceptable is against a
  presupposition of uniqueness.
* *Either Gennaro doesn't have a credit card, or he paid with it* is judged true of someone with a
  card he paid with and another he did not. In the mixed scenario only Hofmann predicts truth
  outright, and Elliott does where the question is whether some card was used.
* *Either Gabe doesn't have an umbrella, or he forgot to bring it* has a universal reading, so it is
  not true in the mixed scenario. No column of the table fits both this and the credit card
  sentence. Elliott's theory fits both if the question changes with the sentence.

## Implementation notes

A mismatch with a judgment is a mismatch with a theory together with auxiliary assumptions: that
the domain of quantification has all the individuals of the scenario, that the logical form is the
one the study gives, and, for Chatain, that a sentence is judged true only if it is true under every
choice function. `gap` and `both` are not themselves judgments, and what speakers report where a
theory yields one of them is left open.

The rows on credit cards, umbrellas and sage plants are treated as instances of the bathroom
sentence, with the predicates replaced.

## TODO

* Other sentences: the reversed disjunction, the negated disjunction, and the conditional.

## References

* [abney-keshet-2025]
* [chatain-2025]
* [elliott-2023]
* [elliott-sudo-2025]
* [hofmann-2025]
-/

@[expose] public section

namespace BathroomDisjunction

/-! ### The scenarios -/

/-- The scenarios for a bathroom disjunction, by the number of bathrooms and how many of them are
upstairs. -/
inductive Scenario where
  /-- There is no bathroom. -/
  | noBathroom
  /-- There is one bathroom, and it is upstairs. -/
  | oneUpstairs
  /-- There is one bathroom, and it is not upstairs. -/
  | oneElsewhere
  /-- There are several bathrooms, all upstairs. -/
  | allUpstairs
  /-- There are several bathrooms, some upstairs and some not. -/
  | mixed
  /-- There are several bathrooms, none upstairs. -/
  | noneUpstairs
  deriving DecidableEq, Repr, Fintype

variable {E : Type} {b u : E → Prop}

/-- The scenario holds where `b` are the bathrooms and `u` the things upstairs. -/
def Scenario.Holds (b u : E → Prop) : Scenario → Prop
  | noBathroom => ¬ ∃ e, b e
  | oneUpstairs => (∃! e, b e) ∧ ∀ e, b e → u e
  | oneElsewhere => (∃! e, b e) ∧ ∀ e, b e → ¬ u e
  | allUpstairs => (∃ e, b e) ∧ (¬ ∃! e, b e) ∧ ∀ e, b e → u e
  | mixed => (∃ e, b e ∧ u e) ∧ ∃ e, b e ∧ ¬ u e
  | noneUpstairs => (∃ e, b e) ∧ (¬ ∃! e, b e) ∧ ∀ e, b e → ¬ u e

theorem not_existsUnique_of_mixed (h : Scenario.mixed.Holds b u) : ¬ ∃! e, b e := by
  obtain ⟨⟨x, hx, hux⟩, y, hy, huy⟩ := h
  exact fun hu ↦ huy (hu.unique hx hy ▸ hux)

/-- Every choice of bathrooms and things upstairs is in exactly one scenario. -/
theorem existsUnique_holds (b u : E → Prop) : ∃! s : Scenario, s.Holds b u := by
  by_cases h₀ : ∃ e, b e
  · by_cases hA : ∀ e, b e → u e
    · have hN : ¬ ∀ e, b e → ¬ u e := fun h ↦ h₀.elim fun e he ↦ h e he (hA e he)
      have hM : ¬ ∃ e, b e ∧ ¬ u e := fun ⟨e, he, hu⟩ ↦ hu (hA e he)
      by_cases h₁ : ∃! e, b e
      · exact ⟨.oneUpstairs, ⟨h₁, hA⟩, fun s hs ↦ by
          cases s <;> first | exact absurd hs.2 hM | simp_all [Scenario.Holds]⟩
      · exact ⟨.allUpstairs, ⟨h₀, h₁, hA⟩, fun s hs ↦ by
          cases s <;> first | exact absurd hs.2 hM | simp_all [Scenario.Holds]⟩
    · by_cases hN : ∀ e, b e → ¬ u e
      · have hS : ¬ ∃ e, b e ∧ u e := fun ⟨e, he, hu⟩ ↦ hN e he hu
        by_cases h₁ : ∃! e, b e
        · exact ⟨.oneElsewhere, ⟨h₁, hN⟩, fun s hs ↦ by
            cases s <;> first | rfl | exact absurd hs.2 hA | exact absurd hs.2.2 hA |
              exact absurd h₀ hs | exact absurd hs.1 hS | exact absurd h₁ hs.2.1⟩
        · exact ⟨.noneUpstairs, ⟨h₀, h₁, hN⟩, fun s hs ↦ by
            cases s <;> first | rfl | exact absurd hs.2 hA | exact absurd hs.2.2 hA |
              exact absurd h₀ hs | exact absurd hs.1 hS | exact absurd hs.1 h₁⟩
      · have hM : Scenario.mixed.Holds b u := by
          push Not at hA hN
          exact ⟨hN, hA⟩
        exact ⟨.mixed, hM, fun s hs ↦ by
          cases s <;> first | rfl | exact absurd hs.2 hA | exact absurd hs.2.2 hA |
            exact absurd h₀ hs | exact absurd hs.2 hN | exact absurd hs.2.2 hN⟩
  · refine ⟨.noBathroom, h₀, fun s hs ↦ ?_⟩
    cases s
    exacts [rfl, absurd hs.1.exists h₀, absurd hs.1.exists h₀, absurd hs.1 h₀,
      absurd (hs.1.imp fun _ h ↦ h.1) h₀, absurd hs.1 h₀]

/-! ### The predictions -/

/-- The theories compared. -/
inductive Theory where
  /-- Flat update with propositional contexts. -/
  | hofmann
  /-- Bilateral update, before exhaustification. -/
  | elliott
  /-- Bilateral update asserted exhaustively, at the question that distinguishes every world. -/
  | elliottExh
  /-- Summation pronouns with a presupposition of uniqueness. -/
  | abneyKeshet
  /-- Choice functions over a witness set, supervaluated. -/
  | chatain
  deriving DecidableEq, Repr, Fintype

namespace Theory

variable {W : Type}

/-- The outcome of the bathroom disjunction at a world by a theory, computed in the model of its
study. -/
noncomputable def outcome (B U : E → W → Prop) (w : W) : Theory → Outcome
  | hofmann => Hofmann2025.bathroomOutcome B U w
  | elliott => Elliott2023.bathroomOutcome B U w
  | elliottExh => Elliott2023.bathroomOutcomeExh B U ⊥ w
  | abneyKeshet => AbneyKeshet2025.bathroomOutcome B U w
  | chatain => Chatain2025.bathroomOutcome (fun w ↦ {e | B e w}) (fun w e ↦ U e w) w

/-- The outcome that a theory predicts in a scenario. That this is what the models yield is
`outcome_eq_predict`. -/
def predict : Theory → Scenario → Outcome
  | _, .noBathroom | _, .oneUpstairs => .true
  | _, .oneElsewhere => .false
  | abneyKeshet, _ => .failure
  | _, .allUpstairs => .true
  | _, .noneUpstairs => .false
  | hofmann, .mixed => .true
  | elliott, .mixed => .both
  | elliottExh, .mixed | chatain, .mixed => .gap

/-- The conditions under which each theory has the disjunction defined, verified and falsified, in
terms of the bathrooms and the things upstairs. -/
theorem outcome_eq [Nonempty E] (B U : E → W → Prop) (w : W) (t : Theory) :
    t.outcome B U w = match t with
      | hofmann => .ofProps True ((¬ ∃ e, B e w) ∨ ∃ e, B e w ∧ U e w)
          ¬ ((¬ ∃ e, B e w) ∨ ∃ e, B e w ∧ U e w)
      | elliott => .ofProps True ((¬ ∃ e, B e w) ∨ ∃ e, B e w ∧ U e w) (∃ e, B e w ∧ ¬ U e w)
      | elliottExh => .ofProps True
          (((¬ ∃ e, B e w) ∨ ∃ e, B e w ∧ U e w) ∧ ∀ e, B e w → U e w)
          ((∃ e, B e w ∧ ¬ U e w) ∧ (∃ e, B e w) ∧ ∀ e, B e w → ¬ U e w)
      | abneyKeshet => .ofProps ((∃ e, B e w) → ∃! e, B e w)
          ((¬ ∃ e, B e w) ∨ (∃ e, B e w) ∧ ∀ e, B e w → U e w)
          ¬ ((¬ ∃ e, B e w) ∨ (∃ e, B e w) ∧ ∀ e, B e w → U e w)
      | chatain => .ofProps True (∀ e, B e w → U e w)
          ((∃ e, B e w) ∧ ∀ e, B e w → ¬ U e w) := by
  cases t
  · exact Hofmann2025.bathroomOutcome_eq B U w
  · exact Elliott2023.bathroomOutcome_eq B U w
  · simp only [outcome, Elliott2023.bathroomOutcomeExh_eq, Setoid.bot_def, exists_eq_left']
  · exact AbneyKeshet2025.bathroomOutcome_eq B U w
  · exact Chatain2025.bathroomOutcome_eq _ _ w

/-- The outcome by a theory depends only on the scenario that the world is in, and is the one in the
table. -/
theorem outcome_eq_predict [Nonempty E] {B U : E → W → Prop} {w : W} {s : Scenario}
    (h : s.Holds (B · w) (U · w)) (t : Theory) : t.outcome B U w = t.predict s := by
  rw [outcome_eq]
  have hv (e₀ : ∃ e, B e w) (h : ∀ e, B e w → U e w) :
      (∃ e, B e w ∧ U e w) ∧ (¬ ∃ e, B e w ∧ ¬ U e w) ∧ ¬ ∀ e, B e w → ¬ U e w :=
    e₀.elim fun e he ↦ ⟨⟨e, he, h e he⟩, fun ⟨e', he', hu⟩ ↦ hu (h e' he'),
      fun hn ↦ hn e he (h e he)⟩
  have hn (e₀ : ∃ e, B e w) (h : ∀ e, B e w → ¬ U e w) :
      (∃ e, B e w ∧ ¬ U e w) ∧ (¬ ∃ e, B e w ∧ U e w) ∧ ¬ ∀ e, B e w → U e w :=
    e₀.elim fun e he ↦ ⟨⟨e, he, h e he⟩, fun ⟨e', he', hu⟩ ↦ h e' he' hu,
      fun ha ↦ h e he (ha e he)⟩
  cases s with
  | noBathroom =>
    have h₀ : ∀ e, ¬ B e w := not_exists.1 h
    cases t <;> simp [h₀, Outcome.ofProps, predict]
  | oneUpstairs =>
    obtain ⟨h₁, ha⟩ : (∃! e, B e w) ∧ ∀ e, B e w → U e w := h
    obtain ⟨hs, hsn, han⟩ := hv h₁.exists ha
    cases t <;> simp only [h₁, h₁.exists, eq_true ha, hs, hsn, han] <;>
      simp [Outcome.ofProps, predict]
  | oneElsewhere =>
    obtain ⟨h₁, ha⟩ : (∃! e, B e w) ∧ ∀ e, B e w → ¬ U e w := h
    obtain ⟨hs, hsn, han⟩ := hn h₁.exists ha
    cases t <;> simp only [h₁, h₁.exists, eq_true ha, hs, hsn, han] <;>
      simp [Outcome.ofProps, predict]
  | allUpstairs =>
    obtain ⟨h₀, h₁, ha⟩ : (∃ e, B e w) ∧ (¬ ∃! e, B e w) ∧ ∀ e, B e w → U e w := h
    obtain ⟨hs, hsn, han⟩ := hv h₀ ha
    cases t <;> simp only [h₀, h₁, eq_true ha, hs, hsn, han] <;>
      simp [Outcome.ofProps, predict]
  | mixed =>
    have h₁ : ¬ ∃! e, B e w := not_existsUnique_of_mixed h
    obtain ⟨hs, hsn⟩ : (∃ e, B e w ∧ U e w) ∧ ∃ e, B e w ∧ ¬ U e w := h
    have h₀ : ∃ e, B e w := hs.imp fun _ h ↦ h.1
    have ha : ¬ ∀ e, B e w → U e w := fun ha ↦ (hv h₀ ha).2.1 hsn
    have han : ¬ ∀ e, B e w → ¬ U e w := fun han ↦ (hn h₀ han).2.1 hs
    cases t <;> simp only [h₀, h₁, ha, hs, hsn, han] <;>
      simp [Outcome.ofProps, predict]
  | noneUpstairs =>
    obtain ⟨h₀, h₁, ha⟩ : (∃ e, B e w) ∧ (¬ ∃! e, B e w) ∧ ∀ e, B e w → ¬ U e w := h
    obtain ⟨hs, hsn, han⟩ := hn h₀ ha
    cases t <;> simp only [h₀, h₁, eq_true ha, hs, hsn, han] <;>
      simp [Outcome.ofProps, predict]

/-! ### Where the theories part -/

/-- Two theories are separated by a scenario where they predict different outcomes. -/
def Separates (s : Scenario) (t t' : Theory) : Prop := t.predict s ≠ t'.predict s

instance (s : Scenario) (t t' : Theory) : Decidable (Separates s t t') :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- With at most one bathroom, no two theories are separated. -/
theorem not_separates_of_atMostOne :
    ∀ s ∈ [Scenario.noBathroom, .oneUpstairs, .oneElsewhere], ∀ t t', ¬ Separates s t t' := by
  decide

/-- The mixed scenario separates every two theories, except exhaustified Elliott and Chatain. -/
theorem separates_mixed_iff (t t' : Theory) :
    Separates .mixed t t' ↔ t ≠ t' ∧ ¬ (t ∈ [elliottExh, chatain] ∧ t' ∈ [elliottExh, chatain]) := by
  revert t t'
  decide

/-- Where several bathrooms are alike, only Abney and Keshet are separated from the others. -/
theorem separates_several_iff :
    ∀ s ∈ [Scenario.allUpstairs, .noneUpstairs], ∀ t t',
      Separates s t t' ↔ t ≠ t' ∧ (t = abneyKeshet ∨ t' = abneyKeshet) := by
  decide

/-- Elliott's exhaustive assertion, at the question that distinguishes every world, and Chatain's
judgment have the same outcome at every world of every model. -/
theorem outcome_elliottExh_eq_chatain [Nonempty E] (B U : E → W → Prop) (w : W) :
    elliottExh.outcome B U w = chatain.outcome B U w := by
  obtain ⟨s, hs, -⟩ := existsUnique_holds (B · w) (U · w)
  rw [outcome_eq_predict hs, outcome_eq_predict hs]
  cases s <;> rfl

end Theory

/-! ### The question under discussion

In the mixed scenario the outcome of Elliott's exhaustive assertion depends on which other worlds
the question puts in the same cell. -/

section Question

variable {W : Type} [Nonempty E] {B U : E → W → Prop} {w : W}

/-- Outside the mixed scenario the question makes no difference. -/
theorem elliottExh_eq_predict (Q : Setoid W) {s : Scenario} (h : s.Holds (B · w) (U · w))
    (hs : s ≠ .mixed) :
    Elliott2023.bathroomOutcomeExh B U Q w = Theory.elliottExh.predict s := by
  have hm : ¬ Scenario.mixed.Holds (B · w) (U · w) := fun hm ↦
    hs ((existsUnique_holds _ _).unique h hm)
  rw [Elliott2023.bathroomOutcomeExh_eq_bathroomOutcome B U Q hm,
    ← Elliott2023.bathroomOutcomeExh_eq_bathroomOutcome B U ⊥ hm]
  exact Theory.outcome_eq_predict h .elliottExh

/-- Where the question is whether some bathroom is upstairs, and the context has a world where there
are bathrooms and all are upstairs, the disjunction is true in the mixed scenario. -/
theorem elliottExh_mixed_whetherSome (h : Scenario.mixed.Holds (B · w) (U · w))
    (hc : ∃ w', (∃ e, B e w') ∧ ∀ e, B e w' → U e w') :
    Elliott2023.bathroomOutcomeExh B U (Setoid.ker fun w ↦ ∃ e, B e w ∧ U e w) w = .true := by
  obtain ⟨w', ⟨e, he⟩, ha⟩ := hc
  rw [Elliott2023.bathroomOutcomeExh_eq]
  refine Outcome.ofProps_eq_true trivial
    ⟨.inr h.1, w', Setoid.ker_def.2 (propext (iff_of_true h.1 ⟨e, he, ha e he⟩)), ha⟩ ?_
  rintro ⟨-, w'', hw, -, hn⟩
  obtain ⟨e', he', hu⟩ := (Setoid.ker_def.1 hw).mp h.1
  exact hn e' he' hu

/-- Where the question is whether some bathroom is not upstairs, and the context has a world where
there are bathrooms and none is upstairs, the disjunction is false in the mixed scenario. -/
theorem elliottExh_mixed_whetherSomeNot (h : Scenario.mixed.Holds (B · w) (U · w))
    (hc : ∃ w', (∃ e, B e w') ∧ ∀ e, B e w' → ¬ U e w') :
    Elliott2023.bathroomOutcomeExh B U (Setoid.ker fun w ↦ ∃ e, B e w ∧ ¬ U e w) w = .false := by
  obtain ⟨w', ⟨e, he⟩, hn⟩ := hc
  rw [Elliott2023.bathroomOutcomeExh_eq]
  refine Outcome.ofProps_eq_false trivial ?_
    ⟨h.2, w', Setoid.ker_def.2 (propext (iff_of_true h.2 ⟨e, he, hn e he⟩)), ⟨e, he⟩, hn⟩
  rintro ⟨-, w'', hw, ha⟩
  obtain ⟨e', he', hu⟩ := (Setoid.ker_def.1 hw).mp h.2
  exact hu (ha e' he')

end Question

/-! ### The deciding judgments -/

section Judgments

open ElliottSudo2025.Examples

/-- *Either Sue didn't buy a sage plant, or she bought eight others along with it* is acceptable,
where every plant is one of several and was bought along with eight others. Every theory but Abney
and Keshet's has its presuppositions met there. -/
theorem sagePlant_iff (t : Theory) :
    (t.predict .allUpstairs ≠ .failure ↔ ex_14.judgment = .acceptable) ↔ t ≠ .abneyKeshet := by
  revert t
  decide

/-- *Either Gennaro doesn't have a credit card, or he paid with it* is true in the mixed scenario.
Of the columns of the table only Hofmann's has it true there. Elliott has it true at the question
whether some card was used, by `elliottExh_mixed_whetherSome`. -/
theorem creditCard_iff (t : Theory) :
    (t.predict .mixed = .true ↔
      ex_71.readings.lookup "true in the context" = some .acceptable ∧
        Elliott2023.Examples.ex_10.readings.lookup
          "true if Gabe paid with one credit card and not with another" = some .acceptable) ↔
        t = .hofmann := by
  revert t
  decide

/-- *Either Gabe doesn't have an umbrella, or he forgot to bring it* has a universal reading, on
which it is not true in the mixed scenario. Every column but Hofmann's fits it. -/
theorem umbrella_iff (t : Theory) :
    (t.predict .mixed ≠ .true ↔
      Elliott2023.Examples.ex_11b.readings.lookup
        "Gabe forgot to bring every umbrella of his" = some .acceptable) ↔ t ≠ .hofmann := by
  revert t
  decide

end Judgments

end BathroomDisjunction
