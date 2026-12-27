module

public import Linglib.Data.Examples.BarLevFox2020
public import Studies.Aloni2022
public import Studies.BarLevFox2020
public import Studies.DelPinalBassiSauerland2024
public import Studies.Fox2007

/-!
# Four theories of free choice

*You may have cake or ice cream* conveys that you may have either, and *you may not have cake or ice
cream* that you may have neither. Fox derives the first by exhaustifying twice, Bar-Lev and Fox by
including alternatives as well as excluding them, Del Pinal, Bassi and Sauerland by a presupposition
that the options are alike, and Aloni by neglect of the empty state. This file runs the four on the
same scenarios. Either neither option is allowed, just one is, each is but not both together, or
both together are, and every world is in exactly one.

| *you may have cake or ice cream* | Fox | Bar-Lev and Fox | Del Pinal et al. | Aloni |
|---|---|---|---|---|
| neither allowed | false | false | false | false |
| just one allowed | gap | gap | failure | gap |
| each allowed, not both together | true | true | true | true |
| both allowed together | gap | gap | true | true |

| *you may not have cake or ice cream* | Fox | Bar-Lev and Fox | Del Pinal et al. | Aloni |
|---|---|---|---|---|
| neither allowed | true | true | true | true |
| just one allowed | false | false | failure | gap |
| each allowed, not both together | false | false | false | false |
| both allowed together | false | false | false | false |

A *failure* here is a presupposition failure that leaves the sentence neither true nor false.

The tables are `Theory.predict`, and `Theory.outcome_eq_predict` derives them from the models of the
studies, for any worlds in which the options are independent. Fox agrees with Bar-Lev and Fox
throughout (`Theory.not_separates_fox_barLevFox`), so these two sentences do not decide between the
two.

## The judgments that decide

* All four fit the two inferences that Linglib reports, that both options are allowed and that
  neither is (`inferences`).
* Whether the prohibition is false of someone allowed just one option, or neither true nor false,
  separates the implicature theories from the other two. This is the question that the negated
  sentence raises for plural definites in `Comparisons/PluralDefinites.lean`, where there is an
  experiment on it. Linglib has no judgment on it for free choice, so it is a case to test.
* Whether the permission is true of someone allowed to have both together also separates them, but
  this turns on an auxiliary assumption, whether *you may have cake and ice cream* is a relevant
  alternative. Del Pinal, Bassi and Sauerland leave it out, and with it in, their sentence is not
  true there either (`not_true_of_relevant`). Linglib's entry for Simons's *Jane may sing
  or dance* notes that its free choice reading is compatible with permission to do both, which fits
  leaving the alternative out.

## Implementation notes

For the two theories with exhaustification a sentence is verified where its strengthened meaning is
true and falsified where its literal meaning is false, as in `Comparisons/PluralDefinites.lean`. For
Aloni it is verified and falsified where the state of the world alone supports and rejects the
enriched sentence. The models of that study have finitely many worlds accessible from each, so the
comparison does too.

Geurts's account is not a column. It says what a speaker believes who utters the sentence, with
*may* quantifying over the speaker's own beliefs, and does not give the sentence a value at a world
where the permissions are settled.

## TODO

* Wide-scope disjunction, *you may have cake or you may have ice cream*, which Aloni's theory
  covers.
* Free choice under quantifiers and negative factives.

## References

* [aloni-2022]
* [bar-lev-fox-2020]
* [delpinal-bassi-sauerland-2024]
* [fox-2007]
* [geurts-2010]
* [simons-2005]
-/

@[expose] public section

namespace FreeChoice

open Bilattice Exhaustification BarLevFox2020 SetRel

attribute [local simp] Outcome.ofProp Outcome.ofProps Outcome.true Outcome.false Outcome.gap
  Outcome.failure FOUR.T FOUR.F FOUR.U

variable {W : Type*} {acc : W → Finset W} {a b : Set W} {w : W}

/-- The relation that takes a world to the worlds allowed there. -/
def rel (acc : W → Finset W) : SetRel W W := {x | x.2 ∈ acc x.1}

theorem mem_preimage_rel : w ∈ (rel acc).preimage a ↔ ∃ v ∈ acc w, v ∈ a :=
  ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, h, hv⟩, fun ⟨v, h, hv⟩ ↦ ⟨v, hv, h⟩⟩

/-! ### The scenarios -/

/-- The scenarios for a permission, by which of its two options are allowed. -/
inductive Scenario where
  /-- Neither option is allowed. -/
  | neither
  /-- Just one option is allowed. -/
  | justOne
  /-- Each option is allowed, but not both together. -/
  | each
  /-- Both options are allowed together. -/
  | together
  deriving DecidableEq, Repr, Fintype

/-- The scenario holds at `w` of the options `a` and `b`, where `R` gives the worlds allowed. -/
def Scenario.Holds (R : SetRel W W) (a b : Set W) (w : W) : Scenario → Prop
  | neither => w ∉ R.preimage a ∧ w ∉ R.preimage b
  | justOne => ¬ (w ∈ R.preimage a ↔ w ∈ R.preimage b)
  | each => (w ∈ R.preimage a ∧ w ∈ R.preimage b) ∧ w ∉ R.preimage (a ∩ b)
  | together => w ∈ R.preimage (a ∩ b)

theorem mem_preimage_of_inter {R : SetRel W W} (h : w ∈ R.preimage (a ∩ b)) :
    w ∈ R.preimage a ∧ w ∈ R.preimage b :=
  ⟨preimage_mono Set.inter_subset_left h, preimage_mono Set.inter_subset_right h⟩

/-- Every world is in exactly one scenario. -/
theorem existsUnique_holds (R : SetRel W W) (a b : Set W) (w : W) :
    ∃! s : Scenario, s.Holds R a b w := by
  have h := @mem_preimage_of_inter W a b w R
  by_cases ha : w ∈ R.preimage a <;> by_cases hb : w ∈ R.preimage b
  · by_cases hab : w ∈ R.preimage (a ∩ b)
    · refine ⟨.together, hab, fun s hs ↦ ?_⟩
      cases s <;> simp only [Scenario.Holds] at hs ⊢ <;> tauto
    · refine ⟨.each, ⟨⟨ha, hb⟩, hab⟩, fun s hs ↦ ?_⟩
      cases s <;> simp only [Scenario.Holds] at hs ⊢ <;> tauto
  · refine ⟨.justOne, fun e ↦ hb (e.1 ha), fun s hs ↦ ?_⟩
    cases s <;> simp only [Scenario.Holds] at hs ⊢ <;> tauto
  · refine ⟨.justOne, fun e ↦ ha (e.2 hb), fun s hs ↦ ?_⟩
    cases s <;> simp only [Scenario.Holds] at hs ⊢ <;> tauto
  · refine ⟨.neither, ⟨ha, hb⟩, fun s hs ↦ ?_⟩
    cases s <;> simp only [Scenario.Holds] at hs ⊢ <;> tauto

/-- The options are independent in a model: each may be allowed without the other, both may be
allowed without being allowed together, and neither may be. -/
structure Independent (R : SetRel W W) (a b : Set W) : Prop
    extends FreeChoiceWitnesses R a b where
  /-- At some world neither option is allowed. -/
  neither : ∃ w, w ∉ R.preimage (a ∪ b)

/-! ### The predictions -/

/-- The sentences compared. -/
inductive Sentence where
  /-- *You may have cake or ice cream*. -/
  | may
  /-- *You may not have cake or ice cream*. -/
  | mayNot
  deriving DecidableEq, Repr, Fintype

/-- The theories compared. -/
inductive Theory where
  /-- Double exhaustification with innocent exclusion. -/
  | fox
  /-- Exhaustification with innocent inclusion. -/
  | barLevFox
  /-- Presuppositional exhaustification. -/
  | delPinalEtAl
  /-- Bilateral state-based semantics with neglect of the empty state. -/
  | aloni
  deriving DecidableEq, Repr, Fintype

namespace Theory

variable [DecidableEq W]

/-- The outcome of a sentence at a world by a theory, computed in the model of its study. -/
noncomputable def outcome (acc : W → Finset W) (a b : Set W) (w : W) : Theory → Sentence → Outcome
  | fox, .may => Fox2007.mayOutcome (rel acc) a b w
  | fox, .mayNot => Fox2007.mayNotOutcome (rel acc) a b w
  | barLevFox, .may => BarLevFox2020.mayOutcome (rel acc) a b w
  | barLevFox, .mayNot => BarLevFox2020.mayNotOutcome (rel acc) a b w
  | delPinalEtAl, .may => DelPinalBassiSauerland2024.mayOutcome (rel acc) a b w
  | delPinalEtAl, .mayNot => DelPinalBassiSauerland2024.mayNotOutcome (rel acc) a b w
  | aloni, .may => Aloni2022.mayOutcome acc a b w
  | aloni, .mayNot => Aloni2022.mayNotOutcome acc a b w

/-- The outcome that a theory predicts for a sentence in a scenario. That this is what the models
yield is `outcome_eq_predict`. -/
def predict : Theory → Sentence → Scenario → Outcome
  | _, .may, .neither => .false
  | _, .may, .each => .true
  | _, .mayNot, .neither => .true
  | _, .mayNot, .each | _, .mayNot, .together => .false
  | delPinalEtAl, _, .justOne => .failure FOUR.U
  | aloni, _, .justOne => .gap
  | fox, .may, .justOne | barLevFox, .may, .justOne => .gap
  | fox, .mayNot, .justOne | barLevFox, .mayNot, .justOne => .false
  | fox, .may, .together | barLevFox, .may, .together => .gap
  | delPinalEtAl, .may, .together | aloni, .may, .together => .true

/-- The outcome by a theory depends only on the scenario that the world is in, and is the one in the
tables. -/
theorem outcome_eq_predict (hI : Independent (rel acc) a b) {s : Scenario}
    (h : s.Holds (rel acc) a b w) (t : Theory) (φ : Sentence) :
    t.outcome acc a b w φ = t.predict φ s := by
  have hF := hI.toFreeChoiceWitnesses
  have ha : ((rel acc).preimage a \ (rel acc).preimage b).Nonempty := hF.only_left
  have hb : ((rel acc).preimage b \ (rel acc).preimage a).Nonempty := hF.only_right
  have hc : (((rel acc).preimage a ∩ (rel acc).preimage b) \ (rel acc).preimage (a ∩ b)).Nonempty :=
    hF.not_both
  have key : t.outcome acc a b w φ = match t, φ with
      | fox, .may | barLevFox, .may => .ofProps True
          ((w ∈ (rel acc).preimage a ∧ w ∈ (rel acc).preimage b) ∧ w ∉ (rel acc).preimage (a ∩ b))
          (w ∉ (rel acc).preimage a ∧ w ∉ (rel acc).preimage b)
      | fox, .mayNot | barLevFox, .mayNot =>
          .ofProp (w ∉ (rel acc).preimage a ∧ w ∉ (rel acc).preimage b)
      | delPinalEtAl, .may => .ofProps (w ∈ (rel acc).preimage a ↔ w ∈ (rel acc).preimage b)
          (w ∈ (rel acc).preimage a ∧ w ∈ (rel acc).preimage b)
          (w ∉ (rel acc).preimage a ∧ w ∉ (rel acc).preimage b)
      | delPinalEtAl, .mayNot => .ofProps (w ∈ (rel acc).preimage a ↔ w ∈ (rel acc).preimage b)
          (w ∉ (rel acc).preimage a ∧ w ∉ (rel acc).preimage b)
          (w ∈ (rel acc).preimage a ∧ w ∈ (rel acc).preimage b)
      | aloni, .may => .ofProps True (w ∈ (rel acc).preimage a ∧ w ∈ (rel acc).preimage b)
          (w ∉ (rel acc).preimage a ∧ w ∉ (rel acc).preimage b)
      | aloni, .mayNot => .ofProps True (w ∉ (rel acc).preimage a ∧ w ∉ (rel acc).preimage b)
          (w ∈ (rel acc).preimage a ∧ w ∈ (rel acc).preimage b) := by
    cases t <;> cases φ
    · exact Fox2007.mayOutcome_eq w ha hb hc
    · exact Fox2007.mayNotOutcome_eq w ha hb hc hI.neither
    · exact BarLevFox2020.mayOutcome_eq w hF
    · exact BarLevFox2020.mayNotOutcome_eq w hI.neither
    · exact DelPinalBassiSauerland2024.mayOutcome_eq w hF
    · exact DelPinalBassiSauerland2024.mayNotOutcome_eq w hF
    · simpa only [outcome, mem_preimage_rel] using Aloni2022.mayOutcome_eq acc a b w
    · simpa only [outcome, mem_preimage_rel] using Aloni2022.mayNotOutcome_eq acc a b w
  rw [key]
  have hi := @mem_preimage_of_inter W a b w (rel acc)
  cases s <;> simp only [Scenario.Holds] at h
  · cases t <;> cases φ <;> simp [predict, h.1, h.2]
  · by_cases h₁ : w ∈ (rel acc).preimage a <;> by_cases h₂ : w ∈ (rel acc).preimage b <;>
      simp only [h₁, h₂, not_true_eq_false, iff_self] at h <;>
      cases t <;> cases φ <;> simp [predict, h₁, h₂]
  · cases t <;> cases φ <;> simp [predict, h.1.1, h.1.2, h.2]
  · cases t <;> cases φ <;> simp [predict, h, (hi h).1, (hi h).2]

/-! ### Where the theories part -/

/-- Two theories are separated by a sentence in a scenario where they predict different outcomes. -/
def Separates (φ : Sentence) (s : Scenario) (t t' : Theory) : Prop :=
  t.predict φ s ≠ t'.predict φ s

instance (φ : Sentence) (s : Scenario) (t t' : Theory) : Decidable (Separates φ s t t') :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- Neither sentence separates Fox from Bar-Lev and Fox in any scenario. -/
theorem not_separates_fox_barLevFox : ∀ φ s, ¬ Separates φ s fox barLevFox := by
  decide

/-- Where just one option is allowed, the prohibition separates every other two theories. -/
theorem separates_mayNot_justOne_iff : ∀ t t', Separates .mayNot .justOne t t' ↔
    t ≠ t' ∧ ¬ (t ∈ [fox, barLevFox] ∧ t' ∈ [fox, barLevFox]) := by
  decide

/-- Where both options are allowed together, the permission separates the theories that exclude the
conjunctive alternative from the others. -/
theorem separates_may_together_iff : ∀ t t', Separates .may .together t t' ↔
    ¬ (t ∈ [fox, barLevFox] ↔ t' ∈ [fox, barLevFox]) := by
  decide

/-- The prohibition separates no two theories in any other scenario. -/
theorem not_separates_mayNot : ∀ s ≠ Scenario.justOne, ∀ t t', ¬ Separates .mayNot s t t' := by
  decide

end Theory

/-- If the conjunctive alternative is relevant, the sentence of Del Pinal, Bassi and Sauerland is
not true where both options are allowed together. -/
theorem not_true_of_relevant {R : SetRel W W} (hF : FreeChoiceWitnesses R a b)
    (h : Scenario.together.Holds R a b w) :
    pexᴵᴱ⁺ᴵᴵ (fcAlts R a b) (R.preimage (a ∪ b)) (fcAlts R a b) w ≠ .true := by
  rw [ne_eq, DelPinalBassiSauerland2024.pex_and_exh_agree hF, freeChoice hF]
  exact fun hw ↦ hw.2 h

/-! ### The reported inferences -/

open BarLevFox2020.Examples in
/-- The permission is reported to convey that each option is allowed, and the prohibition that
neither is. Every theory has the first sentence true only where each option is allowed, and the
second only where neither is. -/
theorem inferences (t : Theory) :
    (ex_1.readings.map (·.2) = [.acceptable, .acceptable] ∧
      ∀ s, t.predict .may s = .true → s ∈ [.each, .together]) ∧
    (ex_6.readings.lookup "John is allowed to eat neither" = some .acceptable ∧
      ∀ s, t.predict .mayNot s = .true ↔ s = .neither) := by
  revert t
  decide

end FreeChoice
