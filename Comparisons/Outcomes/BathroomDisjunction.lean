module

public import Linglib.Semantics.Outcome
public import Studies.AbneyKeshet2025
public import Studies.Chatain2025
public import Studies.Elliott2023
public import Studies.Hofmann2025

/-!
# Bathroom disjunctions: the outcome maps

This file maps four theories of *either there isn't a bathroom, or it is upstairs* to an `Outcome`,
for `Comparisons/BathroomDisjunction.lean`. Each map is computed from the model of a study, is
stated in a namespace named for that study, and comes with a characterization.

What counts as verifying or falsifying the sentence at a world is in part our reading and not a
claim of the papers. Each map says what it takes.
-/

@[expose] public section

namespace BathroomDisjunction

section

open _root_.Hofmann2025
open DynamicSemantics DynamicSemantics.Update
open DynamicSemantics.Intensional DynamicSemantics.Intensional.DynamicProposition SetRel

namespace Hofmann2025

universe u

variable {W E : Type u}

/-- The outcome of *there isn't an `R`, or it is `S`* at a world. The disjunction is verified where
a speaker can commit to just that world by asserting it, and falsified where a speaker can by
asserting its negation. A pronoun without a referent only narrows the commitments, so nothing here
counts as a presupposition failure. -/
noncomputable def bathroomOutcome (R S : E → W → Prop) (w : W) : Outcome :=
  .ofProps True (nullAssignment ∈ (thereIsntOr R S {w}).dom)
    (nullAssignment ∈ (((existential R υ).not.or (predicate S υ)).not.dec {w}).dom)

theorem bathroomOutcome_eq (R S : E → W → Prop) (w : W) :
    bathroomOutcome R S w = .ofProp ((¬ ∃ e, R e w) ∨ ∃ e, R e w ∧ S e w) := by
  rw [bathroomOutcome, Outcome.ofProp, mem_dom_or_not_predicate,
    (introduces_existential.not.hasTruthSet_or_predicate).not.mem_dom_dec]
  simp only [Set.singleton_subset_iff, Set.mem_compl_iff, Set.mem_union, mem_witnessed,
    Pi.inf_apply, inf_Prop_eq]

end Hofmann2025

end

section

open _root_.Elliott2023 DynamicSemantics BilateralUpdate

/-! ### The donkey disjunction in bilateral update semantics

The donkey disjunction is evaluated at the initial state over the worlds of the context, and read at
one of them. Asserted plainly it is verified where its positive update keeps the world and falsified
where its negative update does, so a world with bathrooms of both kinds does both. Asserted
exhaustively it is verified, or falsified, where the exhaustive assertion of the sentence, or of its
negation, keeps the world. The question under discussion matters only at a world with bathrooms of
both kinds. -/

namespace Elliott2023

variable {W E : Type*} (B U : E → W → Prop)

/-- The state that has every world of the context and no referent. -/
def initial (W E : Type*) : Set (Possibility W Unit (Part E)) :=
  (⊤ : State W Unit E)

theorem novel_initial : State.Novel (initial W E) () := by
  rintro _ ⟨w, rfl⟩
  simp [Possibility.bot]

theorem world_image_initial : Possibility.world '' initial W E = Set.univ :=
  Set.eq_univ_of_forall fun w ↦ ⟨_, ⟨w, rfl⟩, rfl⟩

/-- The outcome of the donkey disjunction at a world, before exhaustification. -/
noncomputable def bathroomOutcome (w : W) : Outcome :=
  .ofProps ((donkey B U ()).Assertable (initial W E))
    (w ∈ Possibility.world '' (donkey B U ()).positive (initial W E))
    (w ∈ Possibility.world '' (donkey B U ()).negative (initial W E))

/-- The outcome of the donkey disjunction at a world, asserted exhaustively relative to the question
under discussion `Q`. -/
noncomputable def bathroomOutcomeExh (Q : Setoid W) (w : W) : Outcome :=
  .ofProps ((donkey B U ()).Assertable (initial W E))
    (w ∈ Possibility.world '' exhAssert Q (donkey B U ()) (initial W E))
    (w ∈ Possibility.world '' exhAssert Q (~(donkey B U ())) (initial W E))

theorem mem_world_positive_initial [Nonempty E] {w : W} :
    w ∈ Possibility.world '' (donkey B U ()).positive (initial W E) ↔
      (¬ ∃ e, B e w) ∨ ∃ e, B e w ∧ U e w := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (mem_positive_donkey B U novel_initial).1 hp with ⟨-, h⟩ | ⟨q, -, e, rfl, h⟩
    exacts [.inl (not_exists.2 h), .inr ⟨e, h⟩]
  · rintro (h | ⟨e, h⟩)
    · exact ⟨.bot w, (mem_positive_donkey B U novel_initial).2
        (.inl ⟨⟨w, rfl⟩, not_exists.1 h⟩), rfl⟩
    · exact ⟨_, (mem_positive_donkey B U novel_initial).2
        (.inr ⟨.bot w, ⟨w, rfl⟩, e, rfl, h⟩), rfl⟩

theorem mem_world_negative_initial {w : W} :
    w ∈ Possibility.world '' (donkey B U ()).negative (initial W E) ↔ ∃ e, B e w ∧ ¬ U e w := by
  rw [mem_world_negative_donkey]
  exact and_iff_right ⟨.bot w, ⟨w, rfl⟩, rfl⟩

theorem bathroomOutcome_eq [Nonempty E] (w : W) :
    bathroomOutcome B U w =
      .ofProps True ((¬ ∃ e, B e w) ∨ ∃ e, B e w ∧ U e w) (∃ e, B e w ∧ ¬ U e w) := by
  rw [bathroomOutcome, mem_world_positive_initial, mem_world_negative_initial,
    eq_true (assertable_donkey B U novel_initial)]

theorem mem_world_exhAssert_initial (Q : Setoid W) (φ : BilateralUpdate W Unit E) {w : W} :
    w ∈ Possibility.world '' exhAssert Q φ (initial W E) ↔
      w ∈ Possibility.world '' φ.positive (initial W E) ∧
        ∃ w', Q w w' ∧ w' ∉ Possibility.world '' φ.negative (initial W E) := by
  simp only [exhAssert, world_image_initial, Set.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨hp, h⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, h⟩
  · rintro ⟨⟨p, hp, rfl⟩, h⟩
    exact ⟨p, ⟨hp, h⟩, rfl⟩

/-- The exhaustified disjunction is verified at a world that verifies the plain one and shares a
cell of the question with a world where every bathroom is in a funny place. It is falsified at a
world that falsifies the plain one and shares a cell with a world that does not verify it. -/
theorem bathroomOutcomeExh_eq [Nonempty E] (Q : Setoid W) (w : W) :
    bathroomOutcomeExh B U Q w = .ofProps True
      (((¬ ∃ e, B e w) ∨ ∃ e, B e w ∧ U e w) ∧ ∃ w', Q w w' ∧ ∀ e, B e w' → U e w')
      ((∃ e, B e w ∧ ¬ U e w) ∧ ∃ w', Q w w' ∧ (∃ e, B e w') ∧ ∀ e, B e w' → ¬ U e w') := by
  rw [bathroomOutcomeExh, mem_world_exhAssert_initial, mem_world_exhAssert_initial, positive_neg,
    negative_neg, eq_true (assertable_donkey B U novel_initial)]
  simp only [mem_world_positive_initial, mem_world_negative_initial, not_exists, not_and, not_not,
    not_or, not_forall]

/-- Where no two bathrooms of a world differ, exhaustification changes nothing, whatever the
question. -/
theorem bathroomOutcomeExh_eq_bathroomOutcome [Nonempty E] (Q : Setoid W) {w : W}
    (h : ¬ ((∃ e, B e w ∧ U e w) ∧ ∃ e, B e w ∧ ¬ U e w)) :
    bathroomOutcomeExh B U Q w = bathroomOutcome B U w := by
  rw [bathroomOutcomeExh_eq, bathroomOutcome_eq]
  congr 1
  · refine propext (and_iff_left_of_imp fun hv ↦ ⟨w, Q.refl w, fun e hB ↦ by_contra fun hU ↦ ?_⟩)
    exact hv.elim (fun hn ↦ hn ⟨e, hB⟩) fun hs ↦ h ⟨hs, e, hB, hU⟩
  · exact propext (and_iff_left_of_imp fun ⟨e, hB, hU⟩ ↦
      ⟨w, Q.refl w, ⟨e, hB⟩, fun e' hB' hU' ↦ h ⟨⟨e', hB', hU'⟩, e, hB, hU⟩⟩)

end Elliott2023

end

section

open _root_.AbneyKeshet2025 PIP

namespace AbneyKeshet2025

variable {W E : Type} (S : Scenario W E) (h : Var → Set (Atom W E)) {w₀ : W}

/-- Where the bathroom disjunction is felicitous, it is true iff there is no bathroom here or the
bathroom here is in a funny place. -/
theorem realize_bathroom143_iff (hw : h .w = world w₀) :
    bathroom143.expandSelf.Realize S.model h ↔
      (¬ ∃ e, S.rel .bathroom w₀ ![e] ∧ S.rel .here w₀ ![e]) ∨
        (∃ e, S.rel .bathroom w₀ ![e] ∧ S.rel .here w₀ ![e]) ∧
          ∀ e, S.rel .bathroom w₀ ![e] ∧ S.rel .here w₀ ![e] → S.rel .funnyPlace w₀ ![e] := by
  rw [expandSelf_bathroom143]
  simp only [Formula.realize_conj, Formula.realize_disj, Formula.realize_neg,
    Formula.realize_labelDef, and_true, realize_mem_world S h hw, realize_sigmaW_bathroomX,
    Set.mem_image, Set.mem_ofPred_eq, Sum.inl.injEq, exists_eq_right, realize_pred₁, hw, world_inj,
    exists_eq_left', Term.sgPronoun, Term.realize_presup, realize_sigmaB_bathroomX S h hw,
    Set.image_nonempty, Set.image_subset_image_iff Sum.inr_injective]
  rfl

/-- The scenario in which the bathrooms, all of them here, are `B` and the things in a funny place
are `U`. -/
def bathroomScenario (B U : E → W → Prop) : Scenario W E where
  acc _ _ := False
  most _ _ := False
  rel c w es := match c with
    | .bathroom => B (es 0) w
    | .here => True
    | .funnyPlace => U (es 0) w
    | _ => False

/-- The outcome of the bathroom disjunction at a world: its classical truth value, and whether its
translation is felicitous. The two are independent in PIP, so an infelicitous disjunction still has
a truth value. -/
noncomputable def bathroomOutcome (B U : E → W → Prop) (w : W) : Outcome :=
  .ofProps (bathroom143.expandSelf.Felicitous (bathroomScenario B U).model fun _ => world w)
    (bathroom143.expandSelf.Realize (bathroomScenario B U).model fun _ => world w)
    (Formula.Realize (bathroomScenario B U).model (fun _ => world w) (.neg bathroom143.expandSelf))

theorem bathroomOutcome_eq (B U : E → W → Prop) (w : W) :
    bathroomOutcome B U w = .ofProps ((∃ e, B e w) → ∃! e, B e w)
      ((¬ ∃ e, B e w) ∨ (∃ e, B e w) ∧ ∀ e, B e w → U e w)
      ¬ ((¬ ∃ e, B e w) ∨ (∃ e, B e w) ∧ ∀ e, B e w → U e w) := by
  rw [bathroomOutcome, Formula.realize_neg, felicitous_bathroom143_iff _ (fun _ => world w) rfl,
    realize_bathroom143_iff _ (fun _ => world w) rfl]
  simp [bathroomScenario]

end AbneyKeshet2025

end

section

open _root_.Chatain2025 Trivalent Quantifier Presupposition Bilattice

namespace Chatain2025

variable {S E : Type*}

/-- The outcome of *either there isn't a `G`, or it `VP`s* at a point: presupposition failure where
some choice function leaves the disjunction undefined, and otherwise the judgment, the
supervaluation of its truth over the choice functions. -/
noncomputable def bathroomOutcome (G : S → Set E) (VP : S → E → Prop) (s : S) : Outcome :=
  let judged := supervaluationOn Set.univ fun f ↦
    joinMiddle (antecedent G s)ᶜ (clause G f VP s) = .true
  .ofProps (∀ f, joinMiddle (antecedent G s)ᶜ (clause G f VP s) ≠ .undefined)
    (judged = .true) (judged = .false)

theorem bathroomOutcome_eq (G : S → Set E) (VP : S → E → Prop) (s : S) :
    bathroomOutcome G VP s = .ofProps True (∀ x ∈ G s, VP s x)
      ((G s).Nonempty ∧ ∀ x ∈ G s, ¬ VP s x) := by
  rw [bathroomOutcome, supervaluationOn_joinMiddle fun _ ↦ Set.mem_univ _,
    eq_true fun f ↦ joinMiddle_compl_antecedent_clause_ne_undefined (f := f)]
  by_cases hG : (G s).Nonempty
  · simp only [compl_eq_false_iff.2 (antecedent_eq_true_iff.2 hG), joinMiddle_false_left,
      supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff]
  · simp only [compl_eq_true_iff.2 (antecedent_eq_false_iff.2 hG), joinMiddle_true_left,
      Set.not_nonempty_iff_eq_empty.1 hG]
    simp

end Chatain2025

end

end BathroomDisjunction
