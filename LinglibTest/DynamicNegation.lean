module

public import Linglib.Semantics.Dynamic.Bilateral
public import Linglib.Semantics.Dynamic.FileChange
public import Linglib.Semantics.Dynamic.RegisterStructure.Basic
public import Linglib.Semantics.Dynamic.Update.Antidomain

/-!
# Tests of dynamic negation

The library has several negations for dynamic meanings. These theorems check three of them against
facts about simple sentences that a theory of negation is expected to get right:

* the antidomain `∼D` of an update, the negation of dynamic predicate logic;
* `PartialUpdate.neg`, Heim's negation, on files;
* `BilateralUpdate.neg`, which swaps the positive and the negative update.

| Fact | Section |
|---|---|
| *It didn't rain* is true just where it did not rain | `Static` |
| *It rained and it didn't rain* is true nowhere | `Static` |
| *It's not the case that a man walked in* is true just where no man walked in | `Indefinite` |
| After it, *he* has no antecedent | `Indefinite` |
| *It's not the case that no man walked in* is true just where a man walked in | `DoubleNegation` |
| A negated sentence has the presuppositions of the sentence | `Presupposition` |

The theories part on whether *he* has an antecedent after the double negation. That is recorded in
`DoubleNegation` for each of them, and is not a fact that any is tested against.

`Limits` tries to break the first fact about indefinites. It fails for the negative test of an
update, which is not meant as a negation of sentences, and for the bilateral negation where the
variable of the indefinite already has a value or where there are no individuals.

The sentences are schematic: `P` stands for *is a man who walked in*, and `x` or `r` for the
variable or register of *a man* and *he*.

## References

* [groenendijk-stokhof-1991]
* [heim-1982]
* [heim-1983]
* [elliott-2023]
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

/-! ### Limits of the tests -/

namespace Limits

open BilateralUpdate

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

end Limits

end LinglibTest.DynamicNegation
