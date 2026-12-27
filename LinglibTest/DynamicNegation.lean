module

public import Linglib.Logic.PIP.Felicity
public import Linglib.Semantics.Dynamic.Bilateral
public import Linglib.Semantics.Dynamic.FileChange
public import Linglib.Semantics.Dynamic.Intensional
public import Linglib.Semantics.Dynamic.RegisterStructure.Basic
public import Linglib.Semantics.Dynamic.Update.Antidomain
public import Linglib.Semantics.Dynamic.Update.Trivalent

/-!
# Tests of dynamic negation

The library has several negations for dynamic meanings. These theorems check six of them against
facts about simple sentences that a theory of negation is expected to get right:

* the antidomain `∼D` of an update, the negation of dynamic predicate logic;
* `PartialUpdate.neg`, Heim's negation, on files;
* `BilateralUpdate.neg`, which swaps the positive and the negative update;
* `PartialUpdate.neg` on sets of worlds, which is the trivalent complement;
* `Intensional.DynamicProposition.not`, Hofmann's negation, which complements the context of a
  clause and keeps its update;
* `w ∉ Σwφ`, the negation of sentences in Abney and Keshet's plural calculus.

| Fact | Section |
|---|---|
| *It didn't rain* is true just where it did not rain | `Static` |
| *It rained and it didn't rain* is true nowhere | `Static` |
| *It's not the case that a man walked in* is true just where no man walked in | `Indefinite` |
| After it, *he* has no antecedent | `Indefinite` |
| *It's not the case that no man walked in* is true just where a man walked in | `DoubleNegation` |
| A negated sentence has the presuppositions of the sentence | `Presupposition` |

Sets of worlds have no variables, so the facts about *a man* and *he* are not stated for them.
Negations defined in a study file are not tested here.

The theories part on whether *he* has an antecedent after the double negation. That is recorded in
`DoubleNegation` for each of them, and is not a fact that any is tested against.

`Limits` tries to break the first fact about indefinites. That fact fails for the negative test of an
update, which is not meant as a negation of sentences, and for the bilateral negation where the
variable of the indefinite already has a value or where there are no individuals. Two other facts
fail for one theory each, so `Limits` has them too. Hofmann's negated pronoun has no
presupposition, and in the plural calculus, read to the letter, a doubly negated sentence is false.

The sentences are schematic: `P` stands for *is a man who walked in*, and `x` or `r` for the
variable or register of *a man* and *he*.

## References

* [groenendijk-stokhof-1991]
* [heim-1982]
* [heim-1983]
* [elliott-2023]
* [hofmann-2025]
* [abney-keshet-2025]
-/

@[expose] public section

namespace LinglibTest.DynamicNegation

open DynamicSemantics SetRel

variable {W V E : Type*}

/-! ### Dynamic predicate logic -/

namespace Relational

open Update RegisterStructure AntidomainMonoid

variable {R S E : Type*} [RegisterStructure R S E] {r : R} {i j : S} {C : Condition S}
  {P : E → Prop}

/-- *A man walked in*: the register gets a value, which is then tested. -/
def aMan (r : R) (P : E → Prop) : Update S := randomAssign r ○ test {k | P (val r k)}

theorem mem_aMan : i ~[(aMan r P : Update S)] j ↔ ∃ e, P e ∧ j = extend i r e := by
  rw [aMan, ← box_singleton, mem_box_singleton_val]

section Static

/-- *It didn't rain*. -/
theorem neg_static : i ~[∼(test C)] j ↔ i = j ∧ i ∉ C := by
  rw [antidomain_test, mem_test_iff_left, Set.mem_compl_iff]

/-- *It rained and it didn't rain*. -/
theorem static_and_neg : ¬ i ~[test C ○ ∼(test C)] j := fun h ↦ by
  obtain ⟨hC, h⟩ := mem_test_comp.1 h
  exact (neg_static.1 h).2 hC

end Static

section Indefinite

/-- *It's not the case that a man walked in*. -/
theorem neg_indefinite : i ~[∼(aMan r P)] j ↔ i = j ∧ ∀ e, ¬ P e := by
  simp only [mem_antidomain, mem_aMan]
  refine and_congr_right fun _ ↦ ⟨fun h e he ↦ h ⟨_, e, he, rfl⟩, ?_⟩
  rintro h ⟨_, e, he, _⟩
  exact h e he

/-- The register has the value it had before, so *he* refers to nobody new. -/
theorem neg_indefinite_no_referent (h : i ~[∼(aMan r P)] j) : val r j = val r i := by
  rw [(mem_antidomain.1 h).1]

end Indefinite

section DoubleNegation

/-- *It's not the case that no man walked in*. The state that comes out is the one that went in, so
the sentence is true where a man walked in, and *he* has no new antecedent. -/
theorem neg_neg_indefinite : i ~[∼∼(aMan r P)] j ↔ i = j ∧ ∃ e, P e := by
  rw [mem_antidomain]
  refine and_congr_right fun _ ↦ ?_
  simp only [neg_indefinite, exists_eq_left', not_forall, not_not]

end DoubleNegation

end Relational

/-! ### File change semantics -/

namespace Files

open PartialUpdate FileChange

variable {F F' : File W V E} {x : V} {P Q : W → E → Prop} {p : Possibility W V E}

/-- *A man walked in*. -/
def aMan (x : V) (P : W → E → Prop) : FileChange W V E := indefinite x (ofFile (File.atomAt x P))

/-- *He sat down*. -/
def he (x : V) (Q : W → E → Prop) : FileChange W V E := definite x (ofFile (File.atomAt x Q))

section Static

variable {A : File W V E}

/-- *It didn't rain*, for a sentence that adds no card. -/
theorem neg_static (hA : A.dom ⊆ F.dom) (h : F' ∈ neg (ofFile A) F) :
    p ∈ F'.sat ↔ p ∈ F.sat ∧ p ∉ A.sat := by
  obtain ⟨G, hG, rfl⟩ := mem_neg.1 h
  obtain rfl := mem_ofFile.1 hG
  rw [File.sat_sdiff_of_dom_subset (by simpa using hA)]
  simp +contextual

/-- *It rained and it didn't rain*. -/
theorem static_and_neg (hA : A.dom ⊆ F.dom) (h : F' ∈ seq (ofFile A) (neg (ofFile A)) F) :
    F'.sat = ∅ := by
  obtain ⟨G, hG, h⟩ := Part.mem_bind_iff.1 h
  obtain rfl := mem_ofFile.1 hG
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  have := (neg_static (hA.trans Set.subset_union_left) h).1 hp
  exact this.2 this.1.2

end Static

section Indefinite

/-- *It's not the case that a man walked in*. -/
theorem neg_indefinite [DecidableEq V] (h : F' ∈ neg (aMan x P) F) :
    p ∈ F'.sat ↔ p ∈ F.sat ∧ ∀ e, ¬ P p.world e := by
  obtain ⟨G, hG, rfl⟩ := mem_neg.1 h
  obtain ⟨hx, hG⟩ := mem_indefinite.1 hG
  obtain rfl := mem_ofFile.1 hG
  rw [File.mem_sat_sdiff]
  refine and_congr_right fun hp ↦ ⟨fun hno e he ↦ ?_, fun hno q hq hqp ↦ ?_⟩
  · have hu := Possibility.eqOn_update (p := p) hx e
    exact hno (p.update x e)
      ⟨(File.mem_sat_congr hu).1 hp, File.mem_sat_atomAt.2 (by simpa using he)⟩ hu.symm
  · exact hno _ (hqp.world_eq ▸ File.mem_sat_atomAt.1 hq.2)

/-- *It's not the case that a man walked in. He sat down.* -/
theorem neg_indefinite_no_referent (h : F' ∈ neg (aMan x P) F) : ¬ (he x Q).Admits F' := by
  obtain ⟨G, hG, _⟩ := mem_neg.1 h
  exact not_admits_definite_of_mem_neg (mem_indefinite.1 hG).1 h

end Indefinite

section DoubleNegation

/-- *It's not the case that no man walked in*. -/
theorem neg_neg_indefinite [DecidableEq V] (h : F' ∈ neg (neg (aMan x P)) F) :
    p ∈ F'.sat ↔ p ∈ F.sat ∧ ∃ e, P p.world e := by
  obtain ⟨G, hG, rfl⟩ := mem_neg.1 h
  have hdom : G.dom = F.dom := dom_eq_of_mem_neg hG
  rw [File.sat_sdiff_of_dom_subset hdom.le, Set.mem_sdiff, neg_indefinite hG]
  refine and_congr_right fun hp ↦ ?_
  simp [hp]

/-- *It's not the case that no man walked in. He sat down.* The pronoun has no antecedent. -/
theorem neg_neg_indefinite_no_referent (h : F' ∈ neg (neg (aMan x P)) F) :
    ¬ (he x Q).Admits F' := by
  obtain ⟨G, hG, _⟩ := mem_neg.1 h
  obtain ⟨H, hH, _⟩ := mem_neg.1 hG
  exact not_admits_definite_of_mem_neg (mem_indefinite.1 hH).1 h

end DoubleNegation

section Presupposition

/-- *It's not the case that a man walked in* is felicitous just where the card for *a man* is new,
so the facts above hold of some file. -/
theorem neg_indefinite_presupposition : (neg (aMan x P)).Admits F ↔ x ∉ F.dom :=
  (admits_neg _ _).trans (admits_indefinite.trans (and_iff_left (admits_ofFile _ _)))

/-- *He didn't sit down* is felicitous just where *he sat down* is. -/
theorem neg_presupposition : (neg (he x Q)).Admits F ↔ (he x Q).Admits F := admits_neg _ _

end Presupposition

end Files

/-! ### Bilateral update semantics -/

namespace Bilateral

open BilateralUpdate

variable {s : Set (Possibility W V (Part E))} {p : Possibility W V (Part E)} {x : V}
  {P Q : E → W → Prop} {rain : W → Prop}

section Static

/-- *It didn't rain*. -/
theorem neg_static : p ∈ (~(atom rain)).positive s ↔ p ∈ s ∧ ¬ rain p.world := by simp

/-- *It rained and it didn't rain*. -/
theorem static_and_neg : (atom rain ⊙ ~(atom rain)).positive s = ∅ :=
  Set.eq_empty_of_forall_notMem fun p hp ↦ by
    rw [positive_conj, neg_static, mem_positive_atom] at hp
    exact hp.2 hp.1.2

end Static

section Indefinite

variable [DecidableEq V]

/-- *It's not the case that a man walked in*. -/
theorem neg_indefinite [Nonempty E] (hx : State.Novel s x) :
    p ∈ (~(exists_ x (pred1 P x))).positive s ↔ p ∈ s ∧ ∀ e, ¬ P e p.world := by
  rw [positive_neg, negative_exists_pred1 P hx]; rfl

/-- *It's not the case that a man walked in. He sat down.* The second sentence is neither true nor
false at any point. -/
theorem neg_indefinite_no_referent (hx : State.Novel s x) :
    (pred1 Q x).unknownUpdate ((~(exists_ x (pred1 P x))).positive s) =
      (~(exists_ x (pred1 P x))).positive s :=
  unknownUpdate_pred1_of_novel Q (hx.mono (negative_exists_subset x _ s))

end Indefinite

section DoubleNegation

variable [DecidableEq V]

/-- *It's not the case that no man walked in*. -/
theorem neg_neg_indefinite (hp : p ∈ s) (hx : State.Novel s x) :
    p ∈ lowerClosure ((~~(exists_ x (pred1 P x))).positive s) ↔ ∃ e, P e p.world :=
  mem_lowerClosure_positive_pred1_randomAssign P hp hx

/-- *It's not the case that no man walked in. He sat down.* The pronoun has an antecedent, since
every point gives its variable a value. -/
theorem neg_neg_indefinite_referent :
    State.Familiar ((~~(exists_ x (pred1 P x))).positive s) x :=
  (State.familiar_randomAssign s x).mono Set.inter_subset_left

end DoubleNegation

section Presupposition

/-- *He didn't sit down* is neither true nor false just where *he sat down* is. -/
theorem neg_presupposition : (~(pred1 Q x)).unknownUpdate s = (pred1 Q x).unknownUpdate s :=
  unknownUpdate_neg _ s

end Presupposition

end Bilateral

/-! ### Context change on worlds -/

namespace Contexts

open PartialUpdate ContextChange.Partial

variable {p : W → Trivalent} {s t : Set W} {w : W}

section Static

/-- *It didn't rain*, for a sentence that may have a presupposition. -/
theorem neg_static (h : t ∈ (ofTrivalent p).neg s) : w ∈ t ↔ w ∈ s ∧ p w = .false := by
  rw [← ofTrivalent_neg, mem_ofTrivalent] at h
  rw [h.2, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦ by cases p w <;> decide

/-- *It rained and it didn't rain*. -/
theorem static_and_neg (h : t ∈ seq (ofTrivalent p) (ofTrivalent p).neg s) : t = ∅ := by
  obtain ⟨u, hu, h⟩ := Part.mem_bind_iff.1 h
  obtain ⟨-, rfl⟩ := (mem_ofTrivalent _ _ _).1 hu
  refine Set.eq_empty_of_forall_notMem fun w hw ↦ ?_
  obtain ⟨⟨-, h₁⟩, h₂⟩ := (neg_static h).1 hw
  exact absurd (h₁.symm.trans h₂) (by decide)

end Static

section DoubleNegation

/-- *It's not the case that it didn't rain*. -/
theorem neg_neg_static : (ofTrivalent p).neg.neg = ofTrivalent p := by
  simp only [← ofTrivalent_neg]
  exact congrArg _ (funext fun w ↦ by cases p w <;> rfl)

end DoubleNegation

section Presupposition

/-- *It didn't stop raining* is felicitous just where *it stopped raining* is. -/
theorem neg_presupposition : (ofTrivalent p).neg.Admits s ↔ (ofTrivalent p).Admits s :=
  admits_neg _ _

end Presupposition

end Contexts

/-! ### Intensional compositional DRT -/

namespace Intensional

open DynamicSemantics.Intensional DynamicProposition

universe u

variable {W E : Type u} {g : ℕ → (W →. E)} {dc rain : Set W} {P Q : E → W → Prop} {v : ℕ}

/-- *A man walked in*. A sentence can be asserted by a speaker with commitments `dc` just where its
update has an output. -/
def aMan (v : ℕ) (P : E → W → Prop) : DynamicProposition W E := existential P v

/-- *He sat down*. -/
def he (v : ℕ) (Q : E → W → Prop) : DynamicProposition W E := predicate Q v

theorem hasTruthSet_within : (within rain : DynamicProposition W E).HasTruthSet fun _ ↦ rain :=
  fun g ↦ ⟨⟨g, mem_within.2 ⟨subset_rfl, rfl⟩⟩, fun _ ⟨_, h⟩ ↦ (mem_within.1 h).1⟩

section Static

/-- *It didn't rain*. -/
theorem neg_static : g ∈ ((within rain).not.dec dc).dom ↔ dc ⊆ rainᶜ :=
  hasTruthSet_within.not.mem_dom_dec

/-- *It rained and it didn't rain*. Only a speaker with contradictory commitments can say it. -/
theorem static_and_neg :
    g ∈ ((within rain).dec dc ○ (within rain).not.dec dc).dom ↔ dc = ∅ := by
  constructor
  · rintro ⟨h, k, hk, hh⟩
    have h₁ := hasTruthSet_within.mem_dom_dec.1 ⟨k, hk⟩
    have h₂ := neg_static.1 ⟨h, hh⟩
    exact Set.eq_empty_of_forall_notMem fun w hw ↦ h₂ hw (h₁ hw)
  · rintro rfl
    obtain ⟨k, hk⟩ := (hasTruthSet_within (rain := rain).mem_dom_dec (g := g)).2
      (Set.empty_subset _)
    obtain ⟨h, hh⟩ := (neg_static (rain := rain) (g := k)).2 (Set.empty_subset _)
    exact ⟨h, k, hk, hh⟩

end Static

section Indefinite

/-- *It's not the case that a man walked in*. -/
theorem neg_indefinite : g ∈ ((aMan v P).not.dec dc).dom ↔ ∀ w ∈ dc, ∀ e, ¬ P e w := by
  rw [aMan, hasTruthSet_existential.not.mem_dom_dec]
  simp only [Set.subset_def, Set.mem_compl_iff, mem_witnessed, not_exists]

/-- *It's not the case that a man walked in. He sat down.* Only a speaker with contradictory
commitments can say it. -/
theorem neg_indefinite_no_referent :
    g ∈ ((aMan v P).not.dec dc ○ (he v Q).dec dc).dom ↔ dc = ∅ := by
  rw [aMan, he, introduces_existential.not.mem_dom_comp_predicate, ← Set.subset_inter_iff,
    Set.eq_empty_of_forall_notMem (s := (witnessed P)ᶜ ∩ witnessed (P ⊓ Q))
      fun _ ⟨h, h'⟩ ↦ h (witnessed_mono inf_le_left h'), Set.subset_empty_iff]

end Indefinite

section DoubleNegation

/-- *It's not the case that no man walked in*. -/
theorem neg_neg_indefinite : g ∈ ((aMan v P).not.not.dec dc).dom ↔ ∀ w ∈ dc, ∃ e, P e w := by
  rw [dec_not_not, aMan, hasTruthSet_existential.mem_dom_dec]
  rfl

/-- *It's not the case that no man walked in. He sat down.* The pronoun has an antecedent. -/
theorem neg_neg_indefinite_referent :
    g ∈ ((aMan v P).not.not.dec dc ○ (he v Q).dec dc).dom ↔ ∀ w ∈ dc, ∃ e, P e w ∧ Q e w := by
  rw [dec_not_not, aMan, he, introduces_existential.mem_dom_comp_predicate]
  exact and_iff_right_of_imp (·.trans (witnessed_mono inf_le_left))

end DoubleNegation

end Intensional

/-! ### Plural intensional presuppositional predicate calculus -/

namespace Plural

open PIP

variable {V L α : Type*} {R : ℕ → Type*} [DecidableEq V] {M : Model R α} {g : V → Set α}
  {w x : V} {a : α} {φ : Formula V L R}

/-- The negation of a sentence, `w ∉ Σwφ` ([abney-keshet-2025] (136)): the world is not among those
where the sentence is true. It is not the connective `¬` of the calculus. -/
def not (w : V) (φ : Formula V L R) : Formula V L R := .neg (.mem (.var w) (.sigma w φ))

/-- *It rained*. -/
def rained (w : V) (r : R 0) : Formula V Empty R := .atom r (.var w) ![]

/-- *A man walked in*, with the bracketed variable of an indefinite. -/
def aMan (w x : V) (r : R 1) : Formula V Empty R := .atom r (.var w) ![.bvar x]

/-- *He sat down*, with a pronoun for the one man who walked in. -/
def he (w x : V) (r q : R 1) : Formula V Empty R :=
  .atom q (.var w) ![Term.sgPronoun x (aMan w x r)]

theorem realize_not (hw : g w = {a}) :
    Formula.Realize M g (not w φ) ↔
      ¬ ∃ g', Set.EqOn g' g {y | y ∉ φ.locals ∧ y ≠ w} ∧ a ∈ g' w ∧ Formula.Realize M g' φ := by
  rw [not, Formula.realize_neg, Formula.realize_mem, Term.realize_var, hw,
    ← Term.mem_realize_sigma]
  simp only [Set.singleton_eq_singleton_iff, exists_eq_left']

section Static

variable {r : R 0}

/-- *It didn't rain*. By `hr`, an assumption of [abney-keshet-2025], a predicate is true only of a
world, so of one atom. -/
theorem neg_static (hr : ∀ X ts, M.I r X ts → ∃ b, X = {b}) (hw : g w = {a}) :
    Formula.Realize M g (not w (rained w r)) ↔ ¬ Formula.Realize M g (rained w r) := by
  rw [realize_not hw, not_iff_not]
  constructor
  · rintro ⟨g', -, ha, h⟩
    have h' : M.I r (g' w) _ := h
    obtain ⟨b, hb⟩ := hr _ _ h'
    obtain rfl : a = b := by simpa [hb] using ha
    rw [hb, ← hw] at h'
    exact (congrArg (M.I r (g w)) (Subsingleton.elim _ _)).mp h'
  · exact fun h ↦ ⟨g, fun _ _ ↦ rfl, hw ▸ rfl, h⟩

/-- *It rained and it didn't rain*. -/
theorem static_and_neg (hr : ∀ X ts, M.I r X ts → ∃ b, X = {b}) (hw : g w = {a}) :
    ¬ Formula.Realize M g (.conj (rained w r) (not w (rained w r))) :=
  fun h ↦ (neg_static hr hw).1 h.2 h.1

end Static

section Indefinite

variable {r q : R 1}

theorem realize_aMan : Formula.Realize M g (aMan w x r) ↔ M.I r (g w) ![g x] := by
  rw [aMan, Formula.realize_atom, Term.realize_var]
  exact iff_of_eq (congrArg _ (funext (Fin.forall_fin_one.2 rfl)))

/-- *It's not the case that a man walked in*. -/
theorem neg_indefinite (hr : ∀ X ts, M.I r X ts → ∃ b, X = {b}) (hw : g w = {a}) (hx : x ≠ w) :
    Formula.Realize M g (not w (aMan w x r)) ↔ ∀ X, ¬ M.I r {a} ![X] := by
  rw [realize_not hw, ← not_exists, not_iff_not]
  constructor
  · rintro ⟨g', -, ha, h⟩
    rw [realize_aMan] at h
    obtain ⟨b, hb⟩ := hr _ _ h
    obtain rfl : a = b := by simpa [hb] using ha
    exact ⟨g' x, hb ▸ h⟩
  · rintro ⟨X, h⟩
    refine ⟨Function.update g x X, fun y hy ↦ Function.update_of_ne ?_ _ _, ?_, ?_⟩
    · rintro rfl
      exact hy.1 (by simp [aMan, Expr.locals, List.finRange_succ])
    · rw [Function.update_of_ne hx.symm, hw]; rfl
    · rwa [realize_aMan, Function.update_self, Function.update_of_ne hx.symm, hw]

/-- *It's not the case that a man walked in. He sat down.* The discourse is not both true and
felicitous. -/
theorem neg_indefinite_no_referent (hr : ∀ X ts, M.I r X ts → ∃ b, X = {b}) (hw : g w = {a})
    (hx : x ≠ w) :
    ¬ (Formula.Realize M g (.conj (not w (aMan w x r)) (he w x r q)) ∧
      (Expr.conj (not w (aMan w x r)) (he w x r q)).Felicitous M g) := by
  rintro ⟨hT, -, hf⟩
  have h := ((Formula.realize_conj M g _ _).1 hT).1
  obtain ⟨-, b, hb⟩ := (Term.felicitous_sgPronoun M g x _).1 ((hf h).2 0)
  have hb' : b ∈ Term.realize M g (.sigma x (aMan w x r)) := hb ▸ rfl
  obtain ⟨g', hg, -, h'⟩ := (Term.mem_realize_sigma M g x _ b).1 hb'
  rw [realize_aMan, hg ⟨by simp [aMan, Expr.locals, List.finRange_succ, hx.symm], hx.symm⟩,
    hw] at h'
  exact (neg_indefinite hr hw hx).1 h _ h'

end Indefinite

section Presupposition

/-- As a discourse, a negated sentence is felicitous just where the sentence is. -/
theorem neg_presupposition :
    (Expr.sigma w (not w φ)).Felicitous M g ↔ (Expr.sigma w φ).Felicitous M g := by
  have hl : ∀ y, y ∉ (not w φ).locals := by simp [not, Expr.locals, List.finRange_succ]
  simp only [Term.felicitous_sigma, hl, not_false_iff, true_and]
  simp only [not, Term.felicitous_sigma, Formula.felicitous_neg, Formula.felicitous_mem,
    Term.felicitous_var, true_and]
  refine ⟨fun h ↦ h g fun _ _ ↦ rfl, fun h g' hg g'' hg' ↦ h g'' fun y hy ↦ ?_⟩
  exact (hg' hy).trans (hg hy.2)

end Presupposition

end Plural

/-! ### Limits of the tests -/

namespace Limits

open BilateralUpdate

universe u

/-- The negative test of an update is not a negation of sentences. In a state that leaves open
whether it rained, it leaves nothing, where *it didn't rain* leaves the world where it did not. -/
theorem negTest_ne_neg :
    ContextChange.negTest (ContextChange.up {w : Bool | w = true}) Set.univ = ∅ ∧
      (Set.univ \ ContextChange.up {w : Bool | w = true} Set.univ).Nonempty :=
  ⟨ContextChange.guard_neg fun h ↦ h ⟨true, trivial, rfl⟩, false, trivial, fun h ↦ by
    simpa using h.2⟩

/-- The variable has to be novel. Where it already stands for someone who did not walk in, *it's not
the case that a man walked in* comes out true although someone else did. The clauses for the
existential in [elliott-2023] state no such condition. Heim's indefinite is undefined there
(`Files.neg_indefinite_presupposition`), and the relational one overwrites the old value. -/
theorem neg_indefinite_not_novel :
    ∃ (s : Set (Possibility Unit ℕ (Part Bool))) (P : Bool → Unit → Prop),
      ∃ p ∈ (~(exists_ 0 (pred1 P 0))).positive s, ∃ e, P e p.world := by
  let p : Possibility Unit ℕ (Part Bool) := (Possibility.bot ()).update 0 (.some false)
  refine ⟨{p}, fun e _ ↦ e = true, p, ⟨rfl, ?_, subset_lowerClosure ?_⟩, true, rfl⟩
  · rintro ⟨q, hq, hpq⟩
    obtain ⟨-, e, he, rfl⟩ := mem_positive_pred1.1 hq
    have h := Part.mem_unique ((Possibility.le_def.1 hpq).2 0 false (by simp [p])) he
    exact Bool.false_ne_true h
  · exact mem_negative_pred1.2 ⟨⟨p, rfl, false, by simp [p, Possibility.update]⟩, false,
      by simp [p], Bool.false_ne_true⟩

/-- There has to be an individual. With none, no man walked in, but *it's not the case that a man
walked in* is not true. -/
theorem neg_indefinite_empty :
    ∃ (s : Set (Possibility Unit ℕ (Part Empty))) (P : Empty → Unit → Prop),
      State.Novel s 0 ∧ s.Nonempty ∧ (∀ p ∈ s, ∀ e, ¬ P e p.world) ∧
        (~(exists_ 0 (pred1 P 0))).positive s = ∅ :=
  ⟨{Possibility.bot ()}, fun _ _ ↦ False, by rintro _ rfl; simp [Possibility.bot],
    ⟨_, rfl⟩, fun _ _ _ ↦ not_false, Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, hq, _⟩ ↦ by
      obtain ⟨-, e, -⟩ := mem_negative_pred1.1 hq
      exact e.elim⟩

/-- Hofmann's negated pronoun has no presupposition. *He didn't sit down* can be asserted under any
commitments where *he* refers to nobody. [hofmann-2025] takes the presupposition to be accommodated
under the negation. -/
theorem intensional_neg_presupposition {W E : Type u} {g : ℕ → (W →. E)} {v : ℕ}
    {Q : E → W → Prop} {dc : Set W} (hv : ∀ w, ¬ (g v w).Dom) :
    g ∈ ((Intensional.he v Q).not.dec dc).dom := by
  rw [Intensional.he, Intensional.DynamicProposition.hasTruthSet_predicate.not.mem_dom_dec]
  exact fun w _ h ↦ hv w (Intensional.sat_subset_dom _ _ h)

section Plural

open PIP

variable {V L α : Type*} {R : ℕ → Type*} [DecidableEq V] {M : Model R α} {g : V → Set α}
  {w : V} {a b : α}

/-- Read to the letter, the plural calculus makes every doubly negated sentence false as soon as
there is a second atom `b`. The summation `Σw` in the outer negation runs over all pluralities, and
one that is not a world is never among those where the inner sentence is true. The instance for
example (138) of [abney-keshet-2025] is in `Studies/AbneyKeshet2025.lean`. -/
theorem plural_neg_neg (φ : Formula V L R) (hw : g w = {a}) (hb : b ≠ a) :
    ¬ Formula.Realize M g (Plural.not w (Plural.not w φ)) := by
  rw [Plural.realize_not hw, not_not]
  refine ⟨Function.update g w {a, b}, fun y hy ↦ Function.update_of_ne hy.2 _ _, by simp, ?_⟩
  rintro ⟨c, hc, -⟩
  have hc' : ({a, b} : Set α) = {c} := by
    simpa [Term.realize_var] using (Function.update_self w _ g).symm.trans hc
  exact hb ((hc' ▸ Set.mem_insert_of_mem a rfl : b ∈ ({c} : Set α)).trans
    (hc' ▸ Set.mem_insert a _ : a ∈ ({c} : Set α)).symm)

/-- With `w` restricted to one atom in the scope of the outer negation, double negation cancels.
The definition of summation, [abney-keshet-2025] (27e), has no such restriction. -/
theorem plural_neg_neg_of_sg (φ : Formula V L R) (hw : g w = {a}) :
    Formula.Realize M g (Plural.not w (.conj (.sg (.var w)) (Plural.not w φ))) ↔
      ¬ Formula.Realize M g (Plural.not w φ) := by
  rw [Plural.realize_not hw, not_iff_not]
  constructor
  · rintro ⟨g', hg, ha, ⟨c, hc⟩, h⟩
    have hc' : g' w = {c} := hc
    obtain rfl : a = c := by simpa [hc'] using ha
    obtain rfl : g' = g := funext fun y ↦ by
      by_cases hy : y = w
      · rw [hy, hc', hw]
      · exact hg ⟨by simp [Plural.not, Expr.locals, List.finRange_succ], hy⟩
    exact h
  · exact fun h ↦ ⟨g, fun _ _ ↦ rfl, hw ▸ rfl, ⟨a, hw⟩, h⟩

end Plural

end Limits

end LinglibTest.DynamicNegation
