module

public import Comparisons.BathroomDisjunction
public import Linglib.Semantics.Exhaustification.InnocentExclusion
public import Studies.TrinhHaida2015

/-!
# The alternatives of a bathroom disjunction

`Comparisons/BathroomDisjunction.lean` extends Hofmann's theory by asserting *there isn't a bathroom,
or it is upstairs* exhaustively against *there is a bathroom, and it isn't upstairs*. This file asks
whether theories of where alternatives come from supply that sentence, and whether it can then be
excluded. The semantics is Hofmann's throughout, and the strengthening is an extension of it, not a
claim of that paper.

* **With Atomicity.** On Fox and Katzir's theory as Trinh and Haida restrict it, *there is a bathroom,
  and it is downstairs* is a formal alternative (`Alt.tree_mem_formalAlternatives`). It replaces the
  first clause by its own subclause, *or* by *and*, and *upstairs* by *downstairs*. Among the eleven
  alternatives found this way it is innocently excludable (`downstairs_mem_IE`), and
  exhaustification gives the universal reading (`mem_exhIE_iff`). *There is a bathroom, and it is
  upstairs* does not stand in the way: the two do not cover the disjunction, which is also true where
  there is no bathroom. *There is a bathroom, and it isn't upstairs* is a formal alternative as well,
  though only because the theory lets a pronoun be replaced by *not*, and its negation is not one
  (`isntUpstairs_mem_formalAlternatives`).
* **Without Atomicity.** If a substituted clause may itself be changed, the negation of *there is a
  bathroom, and it isn't upstairs* is an alternative too (`mem_substitutionAlternatives`). The two
  are symmetric, so the first is not innocently excludable (`isntUpstairs_notMem_IE`), and the same
  holds of *there is a bathroom, and it is downstairs* where that means the same.

So the strengthening is available where alternatives obey Atomicity and blocked where they do not.

An exhaustified sentence is false where it is not true, so in the mixed scenario it is false on the
strengthened parse and true on the plain one. The gap in the column `hofmannExh` is what results when
the sentence is counted true, or false, only where both parses agree
(`predict_hofmannExh_eq_parses`).

## Implementation notes

* The eleven alternatives (`Alt`) come from swapping the first clause for its subclause, *or* for
  *and* and *upstairs* for *downstairs*, and from keeping one clause. Longer ones, in which a clause is
  replaced by the whole sentence, are formal alternatives too and are not in the list.
* *Downstairs* is taken to be true of whatever is not upstairs, as in a house of two floors. If a
  bathroom could be on neither, the exclusion would only say that none is downstairs. A predicate with
  no such opposite needs one alternative for each way of failing it.
* The trees are not interpreted. `Alt.tree` and `Alt.clause` give the tree and the meaning of an
  alternative side by side.

## References

* [katzir-2007]
* [fox-katzir-2011]
* [trinh-haida-2015]
* [fox-2007]
* [hofmann-2025]
-/

@[expose] public section

namespace BathroomAlternatives

open BathroomDisjunction

/-- The alternatives considered. -/
inductive Alt where
  /-- *There is a bathroom*, or *there isn't* if `neg`, coordinated by *or*, or *and* if `conj`, with
  *it is upstairs*, or *downstairs* if `down`. -/
  | coord (neg conj down : Bool)
  /-- The first clause alone, with or without its negation. -/
  | first (neg : Bool)
  /-- *It is upstairs*. -/
  | second
  deriving DecidableEq, Fintype

namespace Alt

/-- *There isn't a bathroom, or it is upstairs.* -/
abbrev prejacent : Alt := .coord true false false

/-- *There is a bathroom, and it is downstairs.* -/
abbrev downstairs : Alt := .coord false true true

end Alt

/-! ### Derivation -/

section Trees

open PhraseStructure PhraseStructure.Tree TrinhHaida2015

/-- The words of the sentence and of its alternatives. -/
inductive Word
  | there | is | bathroom | not_ | or_ | and_ | it | upstairs | downstairs
  deriving DecidableEq

/-- *there is a bathroom* -/
def thereIsBathroom : Tree Cat Word :=
  .node .S [.terminal .Pron .there, .node .V [.terminal .Aux .is, .terminal .N .bathroom]]

/-- *it is `p`* -/
def itIs (p : Word) : Tree Cat Word :=
  .node .S [.terminal .Pron .it, .node .V [.terminal .Aux .is, .terminal .Adv p]]

/-- The negation of a clause. -/
def negate (s : Tree Cat Word) : Tree Cat Word := .node .S [.terminal .Neg .not_, s]

/-- The coordination of two clauses. -/
def coordinate (c : Word) (s t : Tree Cat Word) : Tree Cat Word :=
  .node .S [s, .node .S [.terminal .Conj c, t]]

/-- The tree of an alternative. -/
def Alt.tree : Alt → Tree Cat Word
  | .coord n c d => coordinate (if c then .and_ else .or_)
      (if n then negate thereIsBathroom else thereIsBathroom) (itIs (if d then .downstairs else .upstairs))
  | .first n => if n then negate thereIsBathroom else thereIsBathroom
  | .second => itIs .upstairs

/-- The substitution source: the scalar items, and the constituents of the sentence. -/
abbrev source : Set (Tree Cat Word) :=
  FoxKatzir2011.contextualSource {.terminal .Conj .or_, .terminal .Conj .and_,
    .terminal .Adv .upstairs, .terminal .Adv .downstairs} Alt.prejacent.tree ∅

/-- *there is a bathroom, and it isn't upstairs* -/
def isntUpstairs : Tree Cat Word := coordinate .and_ thereIsBathroom (negate (itIs .upstairs))

/-- Every alternative of the list is a formal alternative of the sentence under Atomicity. -/
theorem Alt.tree_mem_formalAlternatives (a : Alt) :
    a.tree ∈ formalAlternatives source Alt.prejacent.tree := by
  rcases a with ⟨_ | _, _ | _, _ | _⟩ | ⟨_ | _⟩ | _ <;>
    simp [Alt.tree, coordinate, negate, itIs, thereIsBathroom, FoxKatzir2011.contextualSource,
      Tree.substitutionSource, ← RoseTree.mem_subtrees, mem_formalAlternatives_node]

/-- *There is a bathroom, and it isn't upstairs* is a formal alternative under Atomicity too, by
replacing *it* by *not* and *is upstairs* by the clause *it is upstairs*. Its negation is not one. -/
theorem isntUpstairs_mem_formalAlternatives :
    isntUpstairs ∈ formalAlternatives source Alt.prejacent.tree ∧
      negate isntUpstairs ∉ formalAlternatives source Alt.prejacent.tree := by
  constructor <;>
    simp [isntUpstairs, Alt.tree, coordinate, negate, itIs, thereIsBathroom,
      FoxKatzir2011.contextualSource, Tree.substitutionSource, ← RoseTree.mem_subtrees,
      mem_formalAlternatives_node]

/-- Successive substitution derives both. -/
theorem mem_substitutionAlternatives :
    isntUpstairs ∈ substitutionAlternatives source Alt.prejacent.tree ∧
      negate isntUpstairs ∈ substitutionAlternatives source Alt.prejacent.tree := by
  have h₁ : Substitutes source Alt.prejacent.tree (coordinate .or_ thereIsBathroom (itIs .upstairs)) :=
    .child _ [] [_] (.here (by decide))
  have h₂ : Substitutes source (coordinate .or_ thereIsBathroom (itIs .upstairs))
      (coordinate .and_ thereIsBathroom (itIs .upstairs)) :=
    .child _ [_] [] (.child _ [] [_] (.here (by decide)))
  have h₃ : Substitutes source (coordinate .and_ thereIsBathroom (itIs .upstairs))
      (coordinate .and_ thereIsBathroom (negate thereIsBathroom)) :=
    .child _ [_] [] (.child _ [_] [] (.here (by decide)))
  have h₄ : Substitutes source (coordinate .and_ thereIsBathroom (negate thereIsBathroom)) isntUpstairs :=
    .child _ [_] [] (.child _ [_] [] (.child _ [_] [] (.here (by decide))))
  have h : isntUpstairs ∈ substitutionAlternatives source Alt.prejacent.tree :=
    .tail (.tail (.tail (.single h₁) h₂) h₃) h₄
  refine ⟨h, ?_⟩
  have h₅ : Substitutes source Alt.prejacent.tree (negate thereIsBathroom) := .here (by decide)
  have h₆ : Substitutes source (negate thereIsBathroom) (negate Alt.prejacent.tree) :=
    .child _ [_] [] (.here (by decide))
  exact .trans (.tail (.single h₅) h₆) (h.lift negate fun _ _ hs ↦ .child _ [_] [] hs)

end Trees

/-! ### Meaning -/

section Meaning

open _root_.Hofmann2025
open DynamicSemantics DynamicSemantics.Update
open DynamicSemantics.Intensional DynamicSemantics.Intensional.DynamicProposition SetRel

variable {W E : Type}

/-- The meaning of an alternative in Hofmann's theory, for bathrooms `R` and things upstairs `S`. -/
def Alt.clause (R S : E → W → Prop) : Alt → DynamicProposition W E
  | .coord n c d => connective (if c then (· ∩ ·) else (· ∪ ·))
      (if n then (existential R υ).not else existential R υ) (predicate (if d then Sᶜ else S) υ)
  | .first n => if n then (existential R υ).not else existential R υ
  | .second => predicate S υ

/-- The worlds where some bathroom is upstairs, or, if `down`, is not. -/
def located (R S : E → W → Prop) (down : Bool) : Set W :=
  {w | ∃ e, R e w ∧ if down then ¬ S e w else S e w}

/-- The truth conditions of an alternative. -/
def Alt.truth (R S : E → W → Prop) : Alt → Set W
  | .coord n c d => {w | if c then (if n then ¬ ∃ e, R e w else ∃ e, R e w) ∧ w ∈ located R S d
      else (if n then ¬ ∃ e, R e w else ∃ e, R e w) ∨ w ∈ located R S d}
  | .first n => {w | if n then ¬ ∃ e, R e w else ∃ e, R e w}
  | .second => ∅

/-- A speaker can commit to a world by asserting an alternative, out of the blue, iff the alternative
is true there. -/
theorem Alt.mem_truth_iff {R S : E → W → Prop} {w : W} (a : Alt) :
    w ∈ a.truth R S ↔ nullAssignment ∈ ((a.clause R S).dec {w}).dom := by
  have hd (d : Bool) : witnessed (R ⊓ if d then Sᶜ else S) = located R S d := by
    cases d <;> rfl
  have hu (A : Set W) : Monotone (A ∪ ·) := fun _ _ h ↦ Set.union_subset_union_right _ h
  have hi (A : Set W) : Monotone (A ∩ ·) := fun _ _ h ↦ Set.inter_subset_inter_right _ h
  have hE := introduces_existential (R := R) (v := υ)
  rcases a with ⟨_ | _, _ | _, d⟩ | ⟨_ | _⟩ | _
  · simp only [Alt.clause, Bool.false_eq_true, ite_false]
    rw [(hE.hasTruthSet_connective_predicate (hu _)).mem_dom_dec, hd, Set.singleton_subset_iff]
    rfl
  · simp only [Alt.clause, Bool.false_eq_true, ite_false, ite_true]
    rw [(hE.hasTruthSet_connective_predicate (hi _)).mem_dom_dec, hd, Set.singleton_subset_iff]
    rfl
  · simp only [Alt.clause, Bool.false_eq_true, ite_false, ite_true]
    rw [(hE.not.hasTruthSet_connective_predicate (hu _)).mem_dom_dec, hd, Set.singleton_subset_iff]
    rfl
  · simp only [Alt.clause, ite_true]
    rw [(hE.not.hasTruthSet_connective_predicate (hi _)).mem_dom_dec, hd, Set.singleton_subset_iff]
    rfl
  · simp only [Alt.clause, Bool.false_eq_true, ite_false]
    rw [hE.hasTruthSet.mem_dom_dec, Set.singleton_subset_iff]
    rfl
  · simp only [Alt.clause, ite_true]
    rw [hE.not.hasTruthSet.mem_dom_dec, Set.singleton_subset_iff]
    rfl
  · simp only [Alt.clause]
    rw [hasTruthSet_predicate.mem_dom_dec, Set.singleton_subset_iff]
    simp [Alt.truth, sat, nullAssignment]

/-- The meaning of *it isn't the case that there is a bathroom and it isn't upstairs*. -/
def notIsntUpstairs (R S : E → W → Prop) : DynamicProposition W E :=
  (connective (· ∩ ·) (existential R υ) (predicate S υ).not).not

/-- That sentence is true where every bathroom is upstairs. -/
theorem mem_dom_notIsntUpstairs {R S : E → W → Prop} {w : W} :
    nullAssignment ∈ ((notIsntUpstairs R S).dec {w}).dom ↔ ∀ e, R e w → S e w := by
  have hT (e : W →. E) (he : IsWitness R (witnessed R) e) :
      (sat S e)ᶜ ⊆ (witnessed R)ᶜ ∪ witnessed (R ⊓ Sᶜ) := fun v hv ↦ by
    by_cases hR : v ∈ witnessed R
    · obtain ⟨a, ha⟩ := Part.dom_iff_mem.1 (he.eq_dom ▸ hR : v ∈ e.Dom)
      exact .inr ⟨a, he.rel ha, fun hS ↦ hv ⟨a, ha, hS⟩⟩
    · exact .inl hR
  have h : (connective (· ∩ ·) (existential R υ) (predicate S υ).not).HasTruthSet
      fun _ ↦ witnessed R ∩ ((witnessed R)ᶜ ∪ witnessed (R ⊓ Sᶜ)) := by
    refine introduces_existential.hasTruthSet_connective hasTruthSet_predicate.not
      (fun _ _ h ↦ Set.inter_subset_inter_right _ h) fun g ↦ ⟨?_, ?_⟩
    · obtain ⟨e, he, hs⟩ := exists_isWitness_sat_eq R Sᶜ
      refine ⟨e, he, Set.Subset.antisymm ?_ (by simpa using hT e he)⟩
      simp only [Function.update_self]
      rintro v hv ⟨a, ha, hS⟩
      rcases hv with hv | hv
      · exact hv ⟨a, he.rel ha⟩
      · obtain ⟨b, hb, hn⟩ := hs.symm ▸ hv
        exact hn (Part.mem_unique ha hb ▸ hS)
    · rintro _ ⟨e, he, rfl⟩
      simpa using hT e he
  rw [notIsntUpstairs, h.not.mem_dom_dec, Set.singleton_subset_iff]
  constructor
  · intro hw e hR
    by_contra hS
    exact hw ⟨⟨e, hR⟩, .inr ⟨e, hR, hS⟩⟩
  · rintro hw ⟨hR, hn | ⟨e, he, hS⟩⟩
    exacts [hn hR, hS (hw e he)]

end Meaning

/-! ### Exclusion

The scenarios are taken as the worlds, with two individuals. -/

section Exclusion

open Exhaustification Scenario

/-- Which of two individuals are bathrooms in a scenario. -/
def bathroom (e : Bool) : Scenario → Prop
  | .noBathroom => False
  | .oneUpstairs | .oneElsewhere => e = true
  | .allUpstairs | .mixed | .noneUpstairs => True

/-- Which of them are upstairs. -/
def upstairs (e : Bool) : Scenario → Prop
  | .oneUpstairs | .allUpstairs => True
  | .mixed => e = true
  | .noBathroom | .oneElsewhere | .noneUpstairs => False

instance (e : Bool) (s : Scenario) : Decidable (bathroom e s) := by
  cases s <;> unfold bathroom <;> infer_instance

instance (e : Bool) (s : Scenario) : Decidable (upstairs e s) := by
  cases s <;> unfold upstairs <;> infer_instance

/-- Each scenario holds at the world that stands for it. -/
theorem holds (s : Scenario) : s.Holds (bathroom · s) (upstairs · s) := by
  cases s <;> simp [Scenario.Holds, bathroom, upstairs, ExistsUnique]

instance (d : Bool) (s : Scenario) : Decidable (s ∈ located bathroom upstairs d) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- The scenarios where an alternative is true. -/
abbrev meaning (a : Alt) : Set Scenario := a.truth bathroom upstairs

instance (a : Alt) : DecidablePred (· ∈ meaning a) := fun s ↦ by
  rcases a with ⟨_, _, _⟩ | _ | _
  · exact inferInstanceAs (Decidable (ite _ _ _))
  · exact inferInstanceAs (Decidable (ite _ _ _))
  · exact isFalse id

/-- *There is a bathroom, and it is downstairs* is innocently excludable. -/
theorem downstairs_mem_IE :
    meaning .downstairs ∈ IE (Set.range meaning) (meaning .prejacent) := by decide

/-- Exhaustification gives the universal reading: the disjunction is true, and no bathroom is
elsewhere. -/
theorem mem_exhIE_iff (s : Scenario) :
    s ∈ exhIE (Set.range meaning) (meaning .prejacent) ↔
      s ∈ [noBathroom, oneUpstairs, allUpstairs] := by
  revert s
  decide

/-- The column `hofmannExh` counts the sentence true, or false, where it is so both plain and
exhaustified. -/
theorem predict_hofmannExh_eq_parses (s : Scenario) :
    Theory.hofmannExh.predict s = Outcome.ofBools
      (decide (s ∈ meaning .prejacent) &&
        decide (s ∈ exhIE (Set.range meaning) (meaning .prejacent)))
      (!decide (s ∈ meaning .prejacent) &&
        !decide (s ∈ exhIE (Set.range meaning) (meaning .prejacent))) true := by
  revert s
  decide

/-- Among any alternatives that contain both *there is a bathroom, and it isn't upstairs* and its
negation, the first is not innocently excludable. -/
theorem isntUpstairs_notMem_IE {ALT : Set (Set Scenario)}
    (h : {s | ∃ e, bathroom e s ∧ ¬ upstairs e s} ∈ ALT)
    (h' : {s | ∀ e, bathroom e s → upstairs e s} ∈ ALT) :
    {s | ∃ e, bathroom e s ∧ ¬ upstairs e s} ∉ IE ALT (meaning .prejacent) := by
  refine notMem_IE_of_subset_union _ _ (Set.toFinite _) h h' (fun s _ ↦ ?_)
    ⟨.mixed, by decide, fun h ↦ absurd (h false trivial) (by decide)⟩
  by_cases hs : ∃ e, bathroom e s ∧ ¬ upstairs e s
  · exact .inl hs
  · exact .inr fun e he ↦ by_contra fun hu ↦ hs ⟨e, he, hu⟩

end Exclusion

end BathroomAlternatives
