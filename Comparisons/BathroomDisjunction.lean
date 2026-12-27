module

public import Linglib.Data.Examples.ElliottSudo2025
public import Linglib.Data.Statistics.ChatainSpectorGregorio2024
public import Linglib.Semantics.Outcome.Interaction
public import Studies.AbneyKeshet2025
public import Studies.Chatain2025
public import Studies.Elliott2023
public import Studies.Hofmann2025
import Mathlib.Tactic.NormNum

/-!
# Four theories of bathroom disjunctions

*Either there isn't a bathroom, or it is upstairs* is analyzed in four studies, which differ in what
they count as a meaning. Each study maps its own analysis to an `Outcome` at a world, and this file
runs the four on the same scenarios. A scenario says how many bathrooms there are, none, one or
several, and whether all, some or none of them are upstairs. There are six, and every world is in
exactly one.

| Scenario | Hofmann | Hofmann, exhaustive* | Elliott, plain | Elliott, exhaustive | Abney and Keshet | Chatain |
|---|---|---|---|---|---|---|
| no bathroom | true | true | true | true | true | true |
| one, upstairs | true | true | true | true | true | true |
| one, elsewhere | false | false | false | false | false | false |
| several, all upstairs | true | true | true | true | true, failure | true |
| several, some upstairs | true | gap | both | gap | false, failure | gap |
| several, none upstairs | false | false | false | false | false, failure | false |

The column marked * is an extension made in this file and is not a claim of Hofmann's paper.

The table is `Theory.predict`, and `Theory.outcome_eq_predict` derives it from the models of the
studies, over any worlds and individuals. Abney and Keshet's theory keeps truth apart from felicity,
so its truth value is given together with the failure of the presupposition. The theories agree
wherever there is at most one bathroom. Abney and Keshet differ from the rest wherever there are
several, and the rest differ from one another only where some bathrooms are upstairs and others are
not.

Exhaustive assertion is shown here at the question that distinguishes every world. There Elliott and
Chatain agree in every scenario, so no judgment on this sentence, in a single scenario, separates
them. At a coarser question Elliott's outcome in the mixed scenario can become true or false, and
in the other scenarios it does not change.

## The extension of Hofmann's theory

Hofmann remarks that strong readings could be derived by keeping the semantics and assuming a
pragmatic strengthening like Elliott's, and does not work this out. Two things are found here when it
is.

* Elliott's strengthening, taken over as it is, does nothing. It asserts a sentence against its
  negation, and in Hofmann's theory no world verifies both (`hofmann_exh_not`).
* It has an effect if the sentence is asserted instead against *there is a bathroom, and it isn't
  upstairs*, which in Hofmann's theory is not equivalent to the negation. The column shows this
  version (`hofmannExhOutcome`). It then agrees with Elliott's exhaustive assertion and with Chatain
  in every model (`Theory.outcome_hofmannExh_eq_chatain`).

The column depends on whether *there is a bathroom, and it isn't upstairs* is considered to be an
alternative. `Comparisons/BathroomAlternatives.lean` tests this against theories of alternatives: it is
one, and can be excluded, on structural theories with an Atomicity constraint, and it cannot be
excluded without that constraint. What makes the strengthened sentence false is a further assumption. As in Elliott's theory, it is false where the alternative is true and the sentence is
not. If it were false wherever its strengthened reading is not true, it would be false in the mixed
scenario.

## The judgments that decide

* *Either Sue didn't buy a sage plant, or she bought eight others along with it* is a scenario with
  several plants, each bought along with eight others. That it is acceptable is against a
  presupposition of uniqueness.
* *Either Gennaro doesn't have a credit card, or he paid with it* is judged true of someone with a
  card he paid with and another he did not. In the mixed scenario only Hofmann's semantics
  predicts truth outright, and Elliott does where the question is whether some card was used.
* *Either Gabe doesn't have an umbrella, or he forgot to bring it* has a universal reading, so it is
  not true in the mixed scenario. No column of the table fits both this and the credit card
  sentence. Elliott's theory fits both if the question changes with the sentence.

## The ratings

Chatain, Spector and Gregorio had *Either there isn't a triangle, or it is blue* rated against
pictures of five of the six scenarios. The mixed scenario was rated above the scenario with one
triangle of another color, and below the one with two blue triangles. A theory is compared with this
by a link from outcomes to ratings, which is an assumption of its own (`Theory.Fits`).

* Under no link does Hofmann's theory fit, since it has the same outcome in the mixed scenario as
  where all the triangles are blue (`Theory.not_fits_hofmann`).
* Abney and Keshet's fits under no link on which presupposition failure never raises a rating
  (`Theory.not_fits_abneyKeshet`).
* Elliott's, plain or exhaustive, Chatain's, and the extension of Hofmann's fit under every link that
  is strictly monotone in the truth order of the four values (`Theory.fits_iff_of_strictMono`).

The ratings are means over participants and trials. A link gives one rating to one outcome, so a
theory on which the sentence is ambiguous, or is sometimes strengthened, is not covered. The
extension of Hofmann's theory fits because its mixed scenario is a gap, and it would not if that
scenario were false. Nearly half of the participants were excluded, most of them because they gave the disjunction a low rating where there
was no triangle, a scenario in which every theory here has it true.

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
* [chatain-spector-gregorio-2024]
* [elliott-2023]
* [elliott-sudo-2025]
* [hofmann-2025]
-/

@[expose] public section

namespace BathroomDisjunction

open Bilattice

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

/-! ### Strengthening Hofmann's theory

This is an extension of the theory of [hofmann-2025], not a part of it. It depends on whether *there is
a bathroom, and it isn't upstairs* is considered to be an alternative. -/

section Extension

open Hofmann2025
open DynamicSemantics DynamicSemantics.Update
open DynamicSemantics.Intensional DynamicSemantics.Intensional.DynamicProposition SetRel

variable {W : Type}

/-- *There is an `R`, and it isn't `S`*, asserted in Hofmann's theory. -/
abbrev thereIsAndNot (R S : E → W → Prop) (dc : Set W) : Update (ℕ → (W →. E)) :=
  (existential R υ).dec dc ○ (predicate S υ).not.dec dc

/-- A speaker can commit to a set of worlds by asserting *there is an `R`, and it isn't `S`* iff some
`R` is not an `S` at each of them. -/
theorem mem_dom_thereIsAndNot {R S : E → W → Prop} {dc : Set W} {g : ℕ → (W →. E)} :
    g ∈ (thereIsAndNot R S dc).dom ↔ dc ⊆ witnessed (R ⊓ Sᶜ) := by
  rw [thereIsAndNot, introduces_existential.mem_dom_comp hasTruthSet_predicate.not]
  simp only [Function.update_self]
  constructor
  · rintro ⟨hR, e, he, hs⟩ w hw
    obtain ⟨a, ha⟩ := Part.dom_iff_mem.1 (he.eq_dom ▸ hR hw : w ∈ e.Dom)
    exact ⟨a, he.rel ha, fun hS ↦ hs hw ⟨a, ha, hS⟩⟩
  · intro h
    obtain ⟨e, he, hs⟩ := exists_isWitness_sat_eq R Sᶜ
    refine ⟨h.trans (witnessed_mono inf_le_left), e, he, fun w hw ⟨a, ha, hS⟩ ↦ ?_⟩
    obtain ⟨b, hb, hn⟩ := hs.symm ▸ h hw
    exact hn (Part.mem_unique ha hb ▸ hS)

/-- The outcome of the bathroom disjunction in Hofmann's theory, strengthened by asserting it
exhaustively against *there is an `R`, and it isn't `S`*. It is verified where a speaker can commit
to the world by asserting it and cannot by asserting the alternative, and falsified the other way
round. -/
noncomputable def hofmannExhOutcome (R S : E → W → Prop) (w : W) : Outcome :=
  let verified := nullAssignment ∈ (thereIsntOr R S {w}).dom
  let alternative := nullAssignment ∈ (thereIsAndNot R S {w}).dom
  .ofProps True (verified ∧ ¬ alternative) (alternative ∧ ¬ verified)

theorem hofmannExhOutcome_eq (R S : E → W → Prop) (w : W) :
    hofmannExhOutcome R S w = .ofProps True
      (((¬ ∃ e, R e w) ∨ ∃ e, R e w ∧ S e w) ∧ ¬ ∃ e, R e w ∧ ¬ S e w)
      ((∃ e, R e w ∧ ¬ S e w) ∧ ¬ ((¬ ∃ e, R e w) ∨ ∃ e, R e w ∧ S e w)) := by
  simp only [hofmannExhOutcome, mem_dom_or_not_predicate, mem_dom_thereIsAndNot,
    Set.singleton_subset_iff, Set.mem_union, Set.mem_compl_iff, mem_witnessed, Pi.inf_apply,
    Pi.compl_apply, inf_Prop_eq, compl_iff_not]

/-- Strengthening the disjunction against its own negation, as Elliott does, changes nothing in
Hofmann's theory. -/
theorem hofmann_exh_not (R S : E → W → Prop) (w : W) :
    let verified := nullAssignment ∈ (thereIsntOr R S {w}).dom
    let negation :=
      nullAssignment ∈ (((existential R υ).not.or (predicate S υ)).not.dec {w}).dom
    .ofProps True (verified ∧ ¬ negation) (negation ∧ ¬ verified) =
      Hofmann2025.bathroomOutcome R S w := by
  have h : nullAssignment ∈ (((existential R υ).not.or (predicate S υ)).not.dec {w}).dom ↔
      ¬ nullAssignment ∈ (thereIsntOr R S {w}).dom := by
    rw [mem_dom_or_not_predicate,
      (introduces_existential.not.hasTruthSet_or_predicate).not.mem_dom_dec]
    simp only [Set.singleton_subset_iff, Set.mem_compl_iff]
  simp only [Hofmann2025.bathroomOutcome, h, not_not, and_self]

end Extension

/-! ### The predictions -/

/-- The theories compared. -/
inductive Theory where
  /-- Flat update with propositional contexts. -/
  | hofmann
  /-- The same, asserted exhaustively. This is an extension made here (`hofmannExhOutcome`). -/
  | hofmannExh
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
  | hofmannExh => hofmannExhOutcome B U w
  | elliott => Elliott2023.bathroomOutcome B U w
  | elliottExh => Elliott2023.bathroomOutcomeExh B U ⊥ w
  | abneyKeshet => AbneyKeshet2025.bathroomOutcome B U w
  | chatain => Chatain2025.bathroomOutcome (fun w ↦ {e | B e w}) (fun w e ↦ U e w) w

/-- The outcome that a theory predicts in a scenario. That this is what the models yield is
`outcome_eq_predict`. -/
def predict : Theory → Scenario → Outcome
  | _, .noBathroom | _, .oneUpstairs => .true
  | _, .oneElsewhere => .false
  | abneyKeshet, .allUpstairs => .failure FOUR.T
  | abneyKeshet, .mixed | abneyKeshet, .noneUpstairs => .failure FOUR.F
  | _, .allUpstairs => .true
  | _, .noneUpstairs => .false
  | hofmann, .mixed => .true
  | elliott, .mixed => .both
  | hofmannExh, .mixed | elliottExh, .mixed | chatain, .mixed => .gap

/-- The conditions under which each theory has the disjunction defined, verified and falsified, in
terms of the bathrooms and the things upstairs. -/
theorem outcome_eq [Nonempty E] (B U : E → W → Prop) (w : W) (t : Theory) :
    t.outcome B U w = match t with
      | hofmann => .ofProps True ((¬ ∃ e, B e w) ∨ ∃ e, B e w ∧ U e w)
          ¬ ((¬ ∃ e, B e w) ∨ ∃ e, B e w ∧ U e w)
      | hofmannExh => .ofProps True
          (((¬ ∃ e, B e w) ∨ ∃ e, B e w ∧ U e w) ∧ ¬ ∃ e, B e w ∧ ¬ U e w)
          ((∃ e, B e w ∧ ¬ U e w) ∧ ¬ ((¬ ∃ e, B e w) ∨ ∃ e, B e w ∧ U e w))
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
  · exact hofmannExhOutcome_eq B U w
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
    cases t <;> simp [h₀, Outcome.ofProps, predict] <;> rfl
  | oneUpstairs =>
    obtain ⟨h₁, ha⟩ : (∃! e, B e w) ∧ ∀ e, B e w → U e w := h
    obtain ⟨hs, hsn, han⟩ := hv h₁.exists ha
    cases t <;> simp only [h₁, h₁.exists, eq_true ha, hs, hsn, han] <;>
      simp [Outcome.ofProps, predict] <;> rfl
  | oneElsewhere =>
    obtain ⟨h₁, ha⟩ : (∃! e, B e w) ∧ ∀ e, B e w → ¬ U e w := h
    obtain ⟨hs, hsn, han⟩ := hn h₁.exists ha
    cases t <;> simp only [h₁, h₁.exists, eq_true ha, hs, hsn, han] <;>
      simp [Outcome.ofProps, predict] <;> rfl
  | allUpstairs =>
    obtain ⟨h₀, h₁, ha⟩ : (∃ e, B e w) ∧ (¬ ∃! e, B e w) ∧ ∀ e, B e w → U e w := h
    obtain ⟨hs, hsn, han⟩ := hv h₀ ha
    cases t <;> simp only [h₀, h₁, eq_true ha, hs, hsn, han] <;>
      simp [Outcome.ofProps, predict] <;> rfl
  | mixed =>
    have h₁ : ¬ ∃! e, B e w := not_existsUnique_of_mixed h
    obtain ⟨hs, hsn⟩ : (∃ e, B e w ∧ U e w) ∧ ∃ e, B e w ∧ ¬ U e w := h
    have h₀ : ∃ e, B e w := hs.imp fun _ h ↦ h.1
    have ha : ¬ ∀ e, B e w → U e w := fun ha ↦ (hv h₀ ha).2.1 hsn
    have han : ¬ ∀ e, B e w → ¬ U e w := fun han ↦ (hn h₀ han).2.1 hs
    cases t <;> simp only [h₀, h₁, ha, hs, hsn, han] <;>
      simp [Outcome.ofProps, predict] <;> rfl
  | noneUpstairs =>
    obtain ⟨h₀, h₁, ha⟩ : (∃ e, B e w) ∧ (¬ ∃! e, B e w) ∧ ∀ e, B e w → ¬ U e w := h
    obtain ⟨hs, hsn, han⟩ := hn h₀ ha
    cases t <;> simp only [h₀, h₁, eq_true ha, hs, hsn, han] <;>
      simp [Outcome.ofProps, predict] <;> rfl

/-! ### Where the theories part -/

/-- Two theories are separated by a scenario where they predict different outcomes. -/
def Separates (s : Scenario) (t t' : Theory) : Prop := t.predict s ≠ t'.predict s

instance (s : Scenario) (t t' : Theory) : Decidable (Separates s t t') :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- With at most one bathroom, no two theories are separated. -/
theorem not_separates_of_atMostOne :
    ∀ s ∈ [Scenario.noBathroom, .oneUpstairs, .oneElsewhere], ∀ t t', ¬ Separates s t t' := by
  decide

/-- The mixed scenario separates every two theories, except the exhaustified ones and Chatain. -/
theorem separates_mixed_iff (t t' : Theory) :
    Separates .mixed t t' ↔ t ≠ t' ∧
      ¬ (t ∈ [hofmannExh, elliottExh, chatain] ∧ t' ∈ [hofmannExh, elliottExh, chatain]) := by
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

/-- Hofmann's theory, extended with the strengthening, has the outcome of Chatain's at every world of
every model. -/
theorem outcome_hofmannExh_eq_chatain [Nonempty E] (B U : E → W → Prop) (w : W) :
    hofmannExh.outcome B U w = chatain.outcome B U w := by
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
    ((t.predict .allUpstairs).defined ↔ ex_14.judgment = .acceptable) ↔ t ≠ .abneyKeshet := by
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

/-! ### The ratings -/

section Ratings

open ChatainSpectorGregorio2024

/-- The scenario that a picture shows, with the shapes mentioned as the bathrooms and those of the
color mentioned as the things upstairs. -/
def scenario : DisjCondition → Scenario
  | .oneFalse => .oneElsewhere
  | .existential => .mixed
  | .universal => .allUpstairs
  | .unique => .oneUpstairs
  | .firstTrue => .noBathroom

namespace Theory

variable {α : Type*} [Preorder α]

/-- A theory fits the ratings under a link from outcomes to ratings if, wherever one condition was
rated significantly above another, the link gives a higher rating to the outcome that the theory
predicts there. A comparison without a significant difference asks nothing of the theory. -/
def Fits (link : Outcome → α) (t : Theory) : Prop :=
  ∀ row ∈ disjTests, row.p.Significant (1 / 20) →
    link (t.predict (scenario row.second)) < link (t.predict (scenario row.first))

/-- To fit the ratings is to have the mixed scenario rated between the scenario with one bathroom
elsewhere and the scenario with several bathrooms upstairs. -/
theorem fits_iff {link : Outcome → α} {t : Theory} :
    t.Fits link ↔ link (t.predict .oneElsewhere) < link (t.predict .mixed) ∧
      link (t.predict .mixed) < link (t.predict .allUpstairs) := by
  have h₁ : (⟨.lt, ⟨22, 17⟩⟩ : Data.Statistics.PValue).Significant (1 / 20) := by
    norm_num [Data.Statistics.Decimal.toRat]
  have h₂ : (⟨.eq, ⟨1746, 10⟩⟩ : Data.Statistics.PValue).Significant (1 / 20) := by
    norm_num [Data.Statistics.Decimal.toRat]
  have h₃ : ¬ (⟨.eq, ⟨267, 3⟩⟩ : Data.Statistics.PValue).Significant (1 / 20) := by
    norm_num [Data.Statistics.Decimal.toRat]
  simp only [Fits, disjTests, scenario, List.forall_mem_cons, h₁, h₂, h₃, forall_const,
    false_imp_iff, List.not_mem_nil, implies_true, and_true]

/-- Hofmann's theory, without the extension, fits under no link. -/
theorem not_fits_hofmann (link : Outcome → α) : ¬ hofmann.Fits link := fun h ↦
  lt_irrefl _ (fits_iff.1 h).2

/-- Abney and Keshet's theory fits under no link on which presupposition failure never raises a
rating. -/
theorem not_fits_abneyKeshet {link : Outcome → α}
    (h : ∀ x, link (.failure x) ≤ link ⟨x, true⟩) : ¬ abneyKeshet.Fits link := fun hf ↦
  ((fits_iff.1 hf).1.trans_le (h FOUR.F)).false

/-- Where the rating depends on the value alone and is strictly monotone in the truth order, the
theories that fit are Elliott's, plain and exhaustive, Chatain's, and the extension of Hofmann's. -/
theorem fits_iff_of_strictMono {link : FOUR → α} (h : StrictMono link) (t : Theory) :
    t.Fits (fun o ↦ link o.value) ↔ t ∈ [hofmannExh, elliott, elliottExh, chatain] := by
  have hU : link FOUR.F < link FOUR.U ∧ link FOUR.U < link FOUR.T :=
    ⟨h (lt_of_le_of_ne (by decide) (by decide)), h (lt_of_le_of_ne (by decide) (by decide))⟩
  have hI : link FOUR.F < link FOUR.I ∧ link FOUR.I < link FOUR.T :=
    ⟨h (lt_of_le_of_ne (by decide) (by decide)), h (lt_of_le_of_ne (by decide) (by decide))⟩
  cases t
  · exact iff_of_false (not_fits_hofmann _) (by decide)
  · exact iff_of_true (fits_iff.2 hU) (by decide)
  · exact iff_of_true (fits_iff.2 hI) (by decide)
  · exact iff_of_true (fits_iff.2 hU) (by decide)
  · exact iff_of_false (not_fits_abneyKeshet (link := fun o ↦ link o.value) fun _ ↦ le_rfl)
      (by decide)
  · exact iff_of_true (fits_iff.2 hU) (by decide)

/-- Two blue triangles and one were not rated significantly differently. Only Abney and Keshet's
theory distinguishes the two scenarios, by the failure of a presupposition. -/
theorem predict_allUpstairs_eq_oneUpstairs_iff (t : Theory) :
    t.predict .allUpstairs = t.predict .oneUpstairs ↔ t ≠ abneyKeshet := by
  revert t
  decide

end Theory

end Ratings

/-! ### Interactions

The input to the search of `Linglib/Semantics/Outcome/Interaction.lean`. The extension of Hofmann's
theory is given to it as an addition, not as a theory. -/

section Interactions

open ChatainSpectorGregorio2024 Interaction Theory

/-- Whether *there is a bathroom, and it isn't upstairs* is true in a scenario, in Hofmann's
theory. -/
def isElsewhere : Scenario → Bool
  | .oneElsewhere | .mixed | .noneUpstairs => true
  | .noBathroom | .oneUpstairs | .allUpstairs => false

theorem isElsewhere_iff {W : Type} {B U : E → W → Prop} {w : W} {s : Scenario}
    (h : s.Holds (B · w) (U · w)) :
    isElsewhere s ↔ Hofmann2025.nullAssignment ∈ (thereIsAndNot B U {w}).dom := by
  rw [mem_dom_thereIsAndNot, Set.singleton_subset_iff]
  change _ ↔ ∃ e, B e w ∧ ¬ U e w
  cases s with
  | noBathroom => exact iff_of_false (by decide) fun ⟨e, he, _⟩ ↦ h ⟨e, he⟩
  | oneUpstairs => exact iff_of_false (by decide) fun ⟨e, he, hu⟩ ↦ hu (h.2 e he)
  | oneElsewhere => exact iff_of_true rfl (h.1.exists.imp fun e he ↦ ⟨he, h.2 e he⟩)
  | allUpstairs => exact iff_of_false (by decide) fun ⟨e, he, hu⟩ ↦ hu (h.2.2 e he)
  | mixed => exact iff_of_true rfl h.2
  | noneUpstairs => exact iff_of_true rfl (h.1.imp fun e he ↦ ⟨he, h.2.2 e he⟩)

/-- The theories as their papers have them. -/
def published : List (Theory × String) :=
  [(hofmann, "Hofmann"), (elliott, "Elliott, plain"), (elliottExh, "Elliott, exhaustive"),
    (abneyKeshet, "Abney & Keshet"), (chatain, "Chatain")]

/-- Exhaustive assertion against the negation. Elliott proposes it, and Hofmann (§4.5) suggests a
strengthening like it. -/
def exhNegation : Addition Theory Scenario where
  name := "exhaustive assertion against the negation"
  source := "Elliott (45); Hofmann §4.5"
  act _ := .exhaust
  appliesTo := published.map Prod.fst
  suggestedFor := [hofmann, elliott]

/-- Exhaustive assertion against *there is a bathroom, and it isn't upstairs*, of which only
Hofmann's version is worked out. -/
def exhElsewhere : Addition Theory Scenario where
  name := "exhaustive assertion against \"there is a bathroom, and it isn't upstairs\""
  source := "this comparison; depends on whether that sentence is an alternative"
  act s := .exhaustAgainst (isElsewhere s)
  appliesTo := [hofmann]

/-- A gap is judged true, as where the question is whether some bathroom is upstairs. -/
def gapTrue : Addition Theory Scenario where
  name := "gaps judged true"
  source := "Champollion, Bumford & Henderson; Chatain §V.1"
  act _ := .resolveGap true
  appliesTo := published.map Prod.fst
  suggestedFor := [chatain]

/-- A gap is judged false, as where the question is whether some bathroom is not upstairs. -/
def gapFalse : Addition Theory Scenario where
  name := "gaps judged false"
  source := "Champollion, Bumford & Henderson; Chatain §V.1"
  act _ := .resolveGap false
  appliesTo := published.map Prod.fst
  suggestedFor := [chatain]

/-- Presupposition failure does not show in the judgment. -/
def failureIgnored : Addition Theory Scenario where
  name := "presupposition failure ignored"
  source := "this comparison"
  act _ := .ignoreFailure
  appliesTo := published.map Prod.fst

/-- Presupposition failure is judged false. -/
def failureFalse : Addition Theory Scenario where
  name := "presupposition failure judged false"
  source := "Bochvar"
  act _ := .failureAsFalse
  appliesTo := published.map Prod.fst

/-- The input to the search. -/
def interactions : Interaction Theory Scenario where
  theories := published
  scenarios := [(.noBathroom, "no bathroom"), (.oneUpstairs, "one, upstairs"),
    (.oneElsewhere, "one, elsewhere"), (.allUpstairs, "several, all upstairs"),
    (.mixed, "several, some upstairs"), (.noneUpstairs, "several, none upstairs")]
  predict := predict
  additions := [exhNegation, exhElsewhere, gapTrue, gapFalse, failureIgnored, failureFalse]
  experiment := "Chatain, Spector & Gregorio, Experiment III: \"several, some upstairs\" was rated above \"one, elsewhere\" and below \"several, all upstairs\"."
  tested := [.oneFalse, .existential, .universal, .unique, .firstTrue].map scenario
  ratedAbove := (disjTests.filter fun row ↦ row.p.Significant (1 / 20)).map fun row ↦
    (scenario row.second, scenario row.first)

/-- The search finds what `hofmann_exh_not` proves of the models. -/
theorem noEffect_hofmann : interactions.NoEffect hofmann exhNegation := by decide

/-- The search finds what `outcome_hofmannExh_eq_chatain` proves of the models. -/
theorem coincide_hofmann_chatain :
    interactions.Coincide hofmann [exhElsewhere] chatain [] := by decide

/-- Chatain's theory with gaps judged false and Abney and Keshet's with presupposition failure
ignored have the same outcome in every scenario. -/
theorem coincide_chatain_abneyKeshet :
    interactions.Coincide chatain [gapFalse] abneyKeshet [failureIgnored] := by decide

end Interactions

end BathroomDisjunction
