module

public import Linglib.Data.Examples.Gajewski2007
public import Studies.Gajewski2007
public import Studies.Romoli2013b
public import Studies.TheilerEtAl2019

/-!
# Three theories of neg-raising

*Bill doesn't think that Mary left* conveys that Bill thinks she didn't. Gajewski derives this from
a presupposition of *think* that its subject has an opinion, which Theiler, Roelofsen and Aloni
recast for complements that may be questions, and Romoli derives it as a scalar implicature. This
file runs the three on the same scenarios. There are three, Bill thinks that Mary left, he thinks
that she didn't, or he has no opinion, and every world where Bill's beliefs are consistent is in
exactly one. The theories agree wherever Bill has an opinion. Where he has none they say the
following.

| Sentence | Gajewski | Theiler, Roelofsen and Aloni | Romoli |
|---|---|---|---|
| *Bill thinks that Mary left* | failure | failure | false |
| *Bill doesn't think that Mary left* | failure | failure | gap |

A *failure* here is a presupposition failure that leaves the sentence neither true nor false.

The table is `Theory.predict`, and `Theory.outcome_eq_predict` derives it from the models of the
studies, for any worlds and beliefs. With a declarative complement no judgment on these sentences
separates the first two theories, which differ on complements that are questions.

## The judgments that decide

* Whether *Bill thinks that Mary left* is false of someone with no opinion, or neither true nor
  false, separates the two kinds of theory. Linglib has no reported judgment on this, so it is a
  case to test and not one that is settled here.
* Two neg-raising predicates under one negation decide on data that Linglib has. The negation
  reaches the lower complement through *believe* over *want* on both theories, and through *want*
  over *believe* only on Romoli's (`lowers_iff`). Given that a strict polarity item needs an
  anti-additive environment, Gajewski's account predicts that *I don't believe John wanted Harry to
  die until tomorrow* is acceptable and *I don't want John to believe Harry died until yesterday* is
  not, as he reports after Horn. Romoli's alternatives alone predict both to be acceptable
  (`stack_iff`).

## Implementation notes

For Romoli, as for the implicature theories in `Comparisons/PluralDefinites.lean`, a sentence is
verified where its strengthened meaning is true and falsified where its literal meaning is false.
Where Bill has no opinion the negated sentence is literally true with a false implicature, which is
the `gap` of the table. The study of Romoli counts it as false there, which is to say that it
looks at the strengthened meaning alone.

Thalmann and Matticchio's predicate is not a column, since their study proves it equal to Gajewski's
(`ThalmannMatticchio2026.negRaising_box_self`).

## TODO

* Neg-raising predicates in the restrictor of a universal, where Romoli derives an inference that
  the presuppositional theories do not (`Romoli2013b.isGreatest_everyWho`).

## References

* [gajewski-2007]
* [romoli-2013b]
* [thalmann-matticchio-2026]
* [theiler-etal-2019]
-/

@[expose] public section

namespace NegatedAttitudes

open Bilattice NegRaising SetRel

attribute [local simp] Outcome.ofProp Outcome.ofProps Outcome.true Outcome.false Outcome.gap
  Outcome.failure FOUR.T FOUR.F FOUR.U

variable {W : Type*} {R H : SetRel W W} {p : Set W} {w : W}

/-! ### The scenarios -/

/-- The scenarios for a belief report, by the subject's opinion about the complement. -/
inductive Scenario where
  /-- The subject thinks that the complement is true. -/
  | thinksSo
  /-- The subject thinks that the complement is false. -/
  | thinksNot
  /-- The subject has no opinion. -/
  | noOpinion
  deriving DecidableEq, Repr, Fintype

/-- The scenario holds at `w` of a subject whose belief worlds are given by `R`, about `p`. -/
def Scenario.Holds (R : SetRel W W) (p : Set W) (w : W) : Scenario → Prop
  | thinksSo => w ∈ R.core p
  | thinksNot => w ∈ R.core pᶜ
  | noOpinion => w ∉ excludedMiddle R p

theorem notMem_core_compl (hw : w ∈ R.dom) (h : w ∈ R.core p) : w ∉ R.core pᶜ :=
  let ⟨_, hu⟩ := hw
  fun hn ↦ hn hu (h hu)

/-- Every world where the subject's beliefs are consistent is in exactly one scenario. -/
theorem existsUnique_holds (hw : w ∈ R.dom) (p : Set W) :
    ∃! s : Scenario, s.Holds R p w := by
  by_cases h₁ : w ∈ R.core p
  · refine ⟨.thinksSo, h₁, fun s hs ↦ ?_⟩
    cases s
    exacts [rfl, absurd hs (notMem_core_compl hw h₁), absurd (Or.inl h₁) hs]
  · by_cases h₂ : w ∈ R.core pᶜ
    · refine ⟨.thinksNot, h₂, fun s hs ↦ ?_⟩
      cases s
      exacts [absurd hs h₁, rfl, absurd (Or.inr h₂) hs]
    · refine ⟨.noOpinion, fun h ↦ h.elim h₁ h₂, fun s hs ↦ ?_⟩
      cases s
      exacts [absurd hs h₁, absurd hs h₂, rfl]

/-! ### The predictions -/

/-- The sentences compared. -/
inductive Sentence where
  /-- *Bill thinks that Mary left*. -/
  | thinks
  /-- *Bill doesn't think that Mary left*. -/
  | doesntThink
  deriving DecidableEq, Repr, Fintype

/-- The theories compared. -/
inductive Theory where
  /-- The predicate presupposes an opinion. -/
  | gajewski
  /-- The predicate presupposes an answer to the polar question of its complement. -/
  | theiler
  /-- Having an opinion is an alternative. -/
  | romoli
  deriving DecidableEq, Repr, Fintype

namespace Theory

/-- The outcome of a sentence at a world by a theory, computed in the model of its study. -/
noncomputable def outcome (R H : SetRel W W) (p : Set W) (w : W) : Theory → Sentence → Outcome
  | gajewski, .thinks => Gajewski2007.thinkOutcome R H p w
  | gajewski, .doesntThink => Gajewski2007.notThinkOutcome R H p w
  | theiler, .thinks => TheilerEtAl2019.thinkOutcome R p w
  | theiler, .doesntThink => TheilerEtAl2019.notThinkOutcome R p w
  | romoli, .thinks => Romoli2013b.thinkOutcome R p w
  | romoli, .doesntThink => Romoli2013b.notThinkOutcome R p w

/-- The outcome that a theory predicts for a sentence in a scenario. That this is what the models
yield is `outcome_eq_predict`. -/
def predict : Theory → Sentence → Scenario → Outcome
  | _, .thinks, .thinksSo | _, .doesntThink, .thinksNot => .true
  | _, .thinks, .thinksNot | _, .doesntThink, .thinksSo => .false
  | romoli, .thinks, .noOpinion => .false
  | romoli, .doesntThink, .noOpinion => .gap
  | gajewski, _, .noOpinion | theiler, _, .noOpinion => .failure FOUR.U

/-- The outcome by a theory depends only on the scenario that the world is in, and is the one in the
table. -/
theorem outcome_eq_predict (hw : w ∈ R.dom) (H : SetRel W W) {s : Scenario}
    (h : s.Holds R p w) (t : Theory) (φ : Sentence) :
    t.outcome R H p w φ = t.predict φ s := by
  have key : (w ∈ excludedMiddle R p ↔ s ≠ .noOpinion) ∧ (w ∈ R.core p ↔ s = .thinksSo) ∧
      (w ∈ R.core pᶜ ↔ s = .thinksNot) := by
    cases s with
    | thinksSo =>
      have h : w ∈ R.core p := h
      simp [h, notMem_core_compl hw h]
    | thinksNot =>
      have h : w ∈ R.core pᶜ := h
      have hn : w ∉ R.core p := fun h' ↦ notMem_core_compl hw h' h
      simp [h, hn]
    | noOpinion =>
      have h : w ∉ excludedMiddle R p := h
      have h₁ : w ∉ R.core p := fun h' ↦ h (.inl h')
      have h₂ : w ∉ R.core pᶜ := fun h' ↦ h (.inr h')
      simp [h, h₁, h₂]
  obtain ⟨hd, ht, hf⟩ := key
  cases t <;> cases φ <;>
    simp only [outcome, TheilerEtAl2019.thinkOutcome_eq_gajewski R H,
      TheilerEtAl2019.notThinkOutcome_eq_gajewski R H, Gajewski2007.thinkOutcome_eq H p hw,
      Gajewski2007.notThinkOutcome_eq H p hw, Romoli2013b.thinkOutcome_eq,
      Romoli2013b.notThinkOutcome_eq p hw, Outcome.ofProp, hd, ht, hf] <;>
    cases s <;> simp [predict]

/-! ### Where the theories part -/

/-- Two theories are separated by a sentence in a scenario where they predict different outcomes. -/
def Separates (φ : Sentence) (s : Scenario) (t t' : Theory) : Prop :=
  t.predict φ s ≠ t'.predict φ s

instance (φ : Sentence) (s : Scenario) (t t' : Theory) : Decidable (Separates φ s t t') :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- Either sentence separates two theories exactly where the subject has no opinion and one of the
two is Romoli's. -/
theorem separates_iff : ∀ φ s t t', Separates φ s t t' ↔
    s = .noOpinion ∧ t ≠ t' ∧ (t = romoli ∨ t' = romoli) := by
  decide

end Theory

/-! ### Two neg-raising predicates under one negation -/

section Stack

/-- The orders of a doxastic and a bouletic predicate under negation. -/
inductive Order where
  /-- *a doesn't believe that b wants `p`*. -/
  | believeWant
  /-- *a doesn't want b to believe `p`*. -/
  | wantBelieve
  deriving DecidableEq, Repr, Fintype

/-- The bases that a model may give the higher predicate, `R`, and the worlds into which its
complement's presupposition projects, `H`. The latter are the subject's belief worlds, so they are
the base itself for *believe*, and may be any for *want*. -/
def Order.Admits (R H : SetRel W W) : Order → Prop
  | believeWant => H = R
  | wantBelieve => True

/-- The accounts of the inference: a presupposition, or an implicature. -/
inductive Account where
  /-- Gajewski's. -/
  | presupposition
  /-- Romoli's, with no further assumption about presupposition. -/
  | implicature
  deriving DecidableEq, Repr, Fintype

/-- The worlds where an account makes a negated neg-raising predicate over another true, with
strengthening. -/
noncomputable def Account.stack (R₁ H R₂ : SetRel W W) (p : Set W) : Account → Set W
  | presupposition => Trivalent.posExt (Gajewski2007.notStack R₁ H R₂ R₂ p)
  | implicature => {w | IsGreatest {i | w ∈ Romoli2013b.stackAlternatives R₁ R₂ p i} (0, 0)}

/-- The negation reaches the lower complement: in every model, the sentence entails the two
predicates over the negated complement. -/
def Account.Lowers (a : Account) (o : Order) : Prop :=
  ∀ (W : Type) (R₁ H R₂ : SetRel W W) (p : Set W), o.Admits R₁ H →
    a.stack R₁ H R₂ p ⊆ R₁.core (R₂.core pᶜ)

/-- The complement is an anti-additive environment in every model. -/
def Account.AntiAdditive (a : Account) (o : Order) : Prop :=
  ∀ (W : Type) (R₁ H R₂ : SetRel W W), o.Admits R₁ H →
    Negation.HasStrength (fun p ↦ a.stack R₁ H R₂ p) .antiAdditive

/-- The negation reaches the lower complement on either account and in either order, except through
*want* over *believe* on the presuppositional account. -/
theorem lowers_iff (a : Account) (o : Order) :
    a.Lowers o ↔ ¬ (a = .presupposition ∧ o = .wantBelieve) := by
  cases a with
  | presupposition =>
    cases o with
    | believeWant =>
      refine iff_of_true (fun W R₁ H R₂ p hH ↦ ?_) (by simp)
      obtain rfl : H = R₁ := hH
      exact Gajewski2007.posExt_notStack_self_subset _ _ _ _
    | wantBelieve =>
      exact iff_of_false (fun h ↦ Gajewski2007.not_posExt_notStack_subset (h _ _ _ _ _ trivial))
        (by simp)
  | implicature =>
    refine iff_of_true (fun W R₁ H R₂ p _ w hw ↦ ?_) (by simp)
    exact fun _ hu ↦ (((Romoli2013b.isGreatest_stack R₁ R₂ p).1 hw).2 hu).2

/-- The lower complement is anti-additive in the same cases. -/
theorem antiAdditive_iff (a : Account) (o : Order) :
    a.AntiAdditive o ↔ ¬ (a = .presupposition ∧ o = .wantBelieve) := by
  cases a with
  | presupposition =>
    cases o with
    | believeWant =>
      refine iff_of_true (fun W R₁ H R₂ hH ↦ ?_) (by simp)
      obtain rfl : H = R₁ := hH
      exact Gajewski2007.isAntiAdditive_posExt_notStack_self _ _ _
    | wantBelieve =>
      exact iff_of_false (fun h ↦
        Gajewski2007.not_isAntiAdditive_posExt_notStack (h _ _ _ _ trivial)) (by simp)
  | implicature =>
    exact iff_of_true (fun W R₁ H R₂ _ ↦ Romoli2013b.isAntiAdditive_stack R₁ R₂) (by simp)

open Gajewski2007.Examples in
/-- The reported judgment on a strict polarity item under each order. -/
def Order.datum : Order → Datum
  | believeWant => ex_97a
  | wantBelieve => ex_97b

/-- If a strict polarity item is acceptable exactly in an anti-additive environment, the
presuppositional account fits the judgments on both orders, and the implicature account does not. -/
theorem stack_iff (a : Account) :
    (∀ o : Order, a.AntiAdditive o ↔ o.datum.judgment = .acceptable) ↔ a = .presupposition := by
  simp only [antiAdditive_iff]
  revert a
  decide

end Stack

end NegatedAttitudes
