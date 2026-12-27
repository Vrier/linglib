module

public import Linglib.Data.Examples.George2011
public import Linglib.Data.Examples.Readers
public import Linglib.Semantics.Outcome
public import Studies.GroenendijkStokhof1984
public import Studies.Karttunen1977

/-!
# Three theories of knowing who

What does Bill have to know for *Bill knows who called* to be true? On the mention-some reading, of
some caller, that they called. On Karttunen's theory, of every caller. On Groenendijk and Stokhof's,
of everyone, whether they called. This file runs the three on the same scenarios, which say who
called and what Bill knows, and every situation is in exactly one.

| *Bill knows who called* | mention-some | Karttunen | Groenendijk and Stokhof |
|---|---|---|---|
| he knows of everyone whether they called | true | true | true |
| he knows all the callers, not that they are all | true | true | false |
| he knows some callers, not all | true | false | false |
| he knows no caller | false | false | false |
| nobody called, and he knows that | false | true | true |
| nobody called, and he doesn't know that | false | false | false |

The table is `Theory.predict`, and `Theory.outcome_eq_predict` derives it from the definitions of
*know* in the studies, for any individuals, worlds and knowledge.

## What decides

* Each two of the theories are separated by one of the first three scenarios with a caller
  (`separates_gs_iff`, `separates_mentionSome_iff`).
* *Bill knows who called, but he doesn't know who didn't* is a contradiction for Groenendijk and
  Stokhof and not on the other two (`rupert`). George reports a sentence of that form about a fixed
  group of students as true. He also says that speakers differ on it, and that *weren't admitted*
  can be taken as *were rejected*, which would remove the contradiction.
* False beliefs decide against all three. Janna and Red both know the one place that sells papers.
  Red also wrongly believes in a second, and only *Janna knows where Rupert can buy a newspaper* is
  judged true. The two are in the same scenario, so no theory here fits both judgments
  (`janna_red`).

## Implementation notes

The mention-some reading is `Question.KnowsSomeAnswer`, after Belnap and after Groenendijk and
Stokhof, who allow it beside their own. The people who might have called are taken to be the same
in every world.

Knowledge is a relation between worlds and need not be reflexive, so a false belief is allowed for,
and the scenarios do not record one.

## TODO

* Intermediate exhaustivity, which adds to Karttunen's theory that Bill has no false belief about
  who called, and is a response to judgments like the last.

## References

* [belnap-1982]
* [george-2011]
* [groenendijk-stokhof-1984]
* [karttunen-1977]
-/

@[expose] public section

namespace KnowingWho

open Question SetRel
open scoped SetRel

variable {E W : Type*} {P : E → Set W} {K : SetRel W W} {w : W}

/-! ### The scenarios -/

/-- The scenarios, by who called and what Bill knows. -/
inductive Scenario where
  /-- Someone called, and he knows of everyone whether they did. -/
  | everyone
  /-- He knows of every caller that they called, but not of all the others that they didn't. -/
  | callers
  /-- He knows of some caller that they called, but not of all. -/
  | someCallers
  /-- Someone called, and he knows of no caller that they did. -/
  | noCaller
  /-- Nobody called, and he knows it. -/
  | nobodyKnown
  /-- Nobody called, and he doesn't know it. -/
  | nobodyUnknown
  deriving DecidableEq, Repr, Fintype

/-- He knows of every caller that they called. -/
def KnowsCallers (P : E → Set W) (K : SetRel W W) (w : W) : Prop :=
  ∀ x, w ∈ P x → w ∈ K.core (P x)

/-- He knows of everyone who didn't call that they didn't. -/
def KnowsOthers (P : E → Set W) (K : SetRel W W) (w : W) : Prop :=
  ∀ x, w ∉ P x → w ∈ K.core (P x)ᶜ

/-- He knows of some caller that they called. -/
def KnowsCaller (P : E → Set W) (K : SetRel W W) (w : W) : Prop :=
  ∃ x, w ∈ P x ∧ w ∈ K.core (P x)

/-- The scenario holds at `w`, where `P x` are the worlds where `x` called and `K` relates a world
to those that Bill's knowledge there leaves open. -/
def Scenario.Holds (P : E → Set W) (K : SetRel W W) (w : W) : Scenario → Prop
  | everyone => (∃ x, w ∈ P x) ∧ KnowsCallers P K w ∧ KnowsOthers P K w
  | callers => (∃ x, w ∈ P x) ∧ KnowsCallers P K w ∧ ¬ KnowsOthers P K w
  | someCallers => KnowsCaller P K w ∧ ¬ KnowsCallers P K w
  | noCaller => (∃ x, w ∈ P x) ∧ ¬ KnowsCaller P K w
  | nobodyKnown => (¬ ∃ x, w ∈ P x) ∧ KnowsOthers P K w
  | nobodyUnknown => (¬ ∃ x, w ∈ P x) ∧ ¬ KnowsOthers P K w

theorem KnowsCallers.knowsCaller (h : KnowsCallers P K w) (hP : ∃ x, w ∈ P x) :
    KnowsCaller P K w :=
  hP.imp fun x hx ↦ ⟨hx, h x hx⟩

theorem KnowsCaller.exists (h : KnowsCaller P K w) : ∃ x, w ∈ P x := h.imp fun _ ↦ And.left

theorem knowsCallers_of_not_exists (h : ¬ ∃ x, w ∈ P x) : KnowsCallers P K w :=
  fun x hx ↦ absurd ⟨x, hx⟩ h

/-- Every situation is in exactly one scenario. -/
theorem existsUnique_holds (P : E → Set W) (K : SetRel W W) (w : W) :
    ∃! s : Scenario, s.Holds P K w := by
  have h₁ := @KnowsCallers.knowsCaller E W P K w
  have h₂ := @KnowsCaller.exists E W P K w
  by_cases hP : ∃ x, w ∈ P x <;> by_cases hc : KnowsCallers P K w <;>
    by_cases ho : KnowsOthers P K w <;> by_cases hs : KnowsCaller P K w
  all_goals first
    | exact absurd (h₁ hc hP) hs
    | exact absurd (h₂ hs) hP
    | exact absurd (knowsCallers_of_not_exists hP) hc
    | exact ⟨.everyone, ⟨hP, hc, ho⟩, fun s hs ↦ by cases s <;> simp_all [Scenario.Holds]⟩
    | exact ⟨.callers, ⟨hP, hc, ho⟩, fun s hs ↦ by cases s <;> simp_all [Scenario.Holds]⟩
    | exact ⟨.someCallers, ⟨hs, hc⟩, fun s hs ↦ by cases s <;> simp_all [Scenario.Holds]⟩
    | exact ⟨.noCaller, ⟨hP, hs⟩, fun s hs ↦ by cases s <;> simp_all [Scenario.Holds]⟩
    | exact ⟨.nobodyKnown, ⟨hP, ho⟩, fun s hs ↦ by cases s <;> simp_all [Scenario.Holds]⟩
    | exact ⟨.nobodyUnknown, ⟨hP, ho⟩, fun s hs ↦ by cases s <;> simp_all [Scenario.Holds]⟩

/-! ### The theories -/

/-- The theories compared. -/
inductive Theory where
  /-- To know some true answer. -/
  | mentionSome
  /-- To know every true answer, and that there is none if there is none. -/
  | karttunen
  /-- To know the actual cell of the partition. -/
  | gs
  deriving DecidableEq, Repr, Fintype

namespace Theory

/-- *Bill knows who called* by a theory. -/
def Knows (P : E → Set W) (K : SetRel W W) (w : W) : Theory → Prop
  | mentionSome => KnowsSomeAnswer (Set.range P) w K
  | karttunen => Karttunen1977.Knows (Karttunen1977.wh (fun _ ↦ Set.univ) P) w K
  | gs => GroenendijkStokhof1984.Knows (GroenendijkStokhof1984.who P) w K

theorem knows_mentionSome_iff : mentionSome.Knows P K w ↔ KnowsCaller P K w := by
  simp [Knows, KnowsSomeAnswer, KnowsCaller, mem_karttunen, and_assoc]

theorem knows_karttunen_iff_of_exists (h : ∃ x, w ∈ P x) :
    karttunen.Knows P K w ↔ KnowsCallers P K w := by
  have hne : Karttunen1977.wh (fun _ ↦ Set.univ) P w ≠ ∅ := fun he ↦ by
    obtain ⟨x, hx⟩ := h
    exact (Karttunen1977.wh_eq_empty_iff w _ P).1 he x trivial hx
  refine ⟨fun hk x hx v hv ↦ hk.1 hv _ ?_, fun hk ↦ ⟨fun v hv q hq ↦ ?_, fun he ↦ absurd he hne⟩⟩
  · exact (Karttunen1977.mem_wh_iff ..).2 ⟨x, trivial, hx, rfl⟩
  · obtain ⟨x, -, hx, rfl⟩ := (Karttunen1977.mem_wh_iff ..).1 hq
    exact hk x hx hv

theorem knows_karttunen_iff_of_not_exists (h : ¬ ∃ x, w ∈ P x) :
    karttunen.Knows P K w ↔ KnowsOthers P K w := by
  refine (Karttunen1977.knows_wh_iff_of_no_witness w _ P K fun x _ hx ↦ h ⟨x, hx⟩).trans ?_
  exact ⟨fun h x _ v hv ↦ h v hv x trivial, fun h' v hv x _ ↦ h' x (fun hx ↦ h ⟨x, hx⟩) hv⟩

theorem knows_gs_iff : gs.Knows P K w ↔ KnowsCallers P K w ∧ KnowsOthers P K w :=
  GroenendijkStokhof1984.knows_who_iff

/-- The outcome of *Bill knows who called* by a theory. -/
noncomputable def outcome (P : E → Set W) (K : SetRel W W) (w : W) (t : Theory) : Outcome :=
  .ofProp (t.Knows P K w)

/-- The outcome that a theory predicts in a scenario. That this is what the definitions yield is
`outcome_eq_predict`. -/
def predict : Theory → Scenario → Outcome
  | _, .everyone => .true
  | gs, .callers => .false
  | _, .callers => .true
  | mentionSome, .someCallers => .true
  | mentionSome, .nobodyKnown => .false
  | _, .nobodyKnown => .true
  | _, _ => .false

/-- The outcome by a theory depends only on the scenario, and is the one in the table. -/
theorem outcome_eq_predict {s : Scenario} (h : s.Holds P K w) (t : Theory) :
    t.outcome P K w = t.predict s := by
  have hP : (s = .nobodyKnown ∨ s = .nobodyUnknown) ∨ ∃ x, w ∈ P x := by
    cases s
    case someCallers => exact .inr h.1.exists
    all_goals first | exact .inr h.1 | exact .inl (by simp)
  have hT (h : t.Knows P K w) : t.outcome P K w = .true := Outcome.ofProp_eq_true h
  have hF (h : ¬ t.Knows P K w) : t.outcome P K w = .false := Outcome.ofProp_eq_false h
  cases s with
  | everyone =>
    refine hT ?_
    cases t
    exacts [knows_mentionSome_iff.2 (h.2.1.knowsCaller h.1),
      (knows_karttunen_iff_of_exists h.1).2 h.2.1, knows_gs_iff.2 h.2]
  | callers =>
    cases t
    exacts [hT (knows_mentionSome_iff.2 (h.2.1.knowsCaller h.1)),
      hT ((knows_karttunen_iff_of_exists h.1).2 h.2.1), hF fun hk ↦ h.2.2 (knows_gs_iff.1 hk).2]
  | someCallers =>
    cases t
    exacts [hT (knows_mentionSome_iff.2 h.1),
      hF fun hk ↦ h.2 ((knows_karttunen_iff_of_exists h.1.exists).1 hk),
      hF fun hk ↦ h.2 (knows_gs_iff.1 hk).1]
  | noCaller =>
    refine hF fun hk ↦ h.2 ?_
    cases t
    exacts [knows_mentionSome_iff.1 hk,
      ((knows_karttunen_iff_of_exists h.1).1 hk).knowsCaller h.1,
      (knows_gs_iff.1 hk).1.knowsCaller h.1]
  | nobodyKnown =>
    cases t
    exacts [hF fun hk ↦ h.1 (knows_mentionSome_iff.1 hk).exists,
      hT ((knows_karttunen_iff_of_not_exists h.1).2 h.2),
      hT (knows_gs_iff.2 ⟨knowsCallers_of_not_exists h.1, h.2⟩)]
  | nobodyUnknown =>
    refine hF fun hk ↦ ?_
    cases t
    exacts [h.1 (knows_mentionSome_iff.1 hk).exists,
      h.2 ((knows_karttunen_iff_of_not_exists h.1).1 hk), h.2 (knows_gs_iff.1 hk).2]

/-! ### Where the theories part -/

/-- Karttunen's theory and Groenendijk and Stokhof's part only where Bill knows all the callers but
not that they are all. -/
theorem separates_gs_iff : ∀ s, karttunen.predict s ≠ gs.predict s ↔ s = .callers := by
  decide

/-- The mention-some reading parts from Karttunen's theory where Bill knows only some of the
callers, and where he knows that nobody called. -/
theorem separates_mentionSome_iff : ∀ s, mentionSome.predict s ≠ karttunen.predict s ↔
    s = .someCallers ∨ s = .nobodyKnown := by
  decide

/-! ### Knowing who and knowing who not -/

/-- On Groenendijk and Stokhof's theory nobody knows who called without knowing who didn't. -/
theorem not_knows_and_not_knows_compl :
    ¬ (gs.Knows P K w ∧ ¬ gs.Knows (fun x ↦ (P x)ᶜ) K w) := by
  simp [Knows, GroenendijkStokhof1984.who_compl]

/-- On the other theories one can. Ann called in both of two worlds, Sue only in the other one, and
Bill cannot tell the two apart. -/
theorem knows_and_not_knows_compl {t : Theory} (ht : t ≠ gs) :
    ∃ (P : Bool → Set Bool) (K : SetRel Bool Bool) (w : Bool),
      t.Knows P K w ∧ ¬ t.Knows (fun x ↦ (P x)ᶜ) K w := by
  let P (x : Bool) : Set Bool := {v | x = true ∨ v = true}
  have hann : KnowsCallers P Set.univ false := fun x hx v _ ↦
    Or.inl (hx.resolve_right Bool.false_ne_true)
  have hsue : ¬ KnowsCaller (fun x ↦ (P x)ᶜ) Set.univ false := fun ⟨x, _, h⟩ ↦
    h (show (false, true) ∈ Set.univ from trivial) (Or.inr rfl)
  have hex : ∃ x, false ∈ P x := ⟨true, Or.inl rfl⟩
  have hex' : ∃ x, false ∈ (P x)ᶜ := ⟨false, by simp [P]⟩
  refine ⟨P, Set.univ, false, ?_⟩
  cases t with
  | mentionSome =>
    exact ⟨knows_mentionSome_iff.2 (hann.knowsCaller hex), fun h ↦ hsue (knows_mentionSome_iff.1 h)⟩
  | karttunen =>
    exact ⟨(knows_karttunen_iff_of_exists hex).2 hann, fun h ↦
      hsue (((knows_karttunen_iff_of_exists hex').1 h).knowsCaller hex')⟩
  | gs => exact absurd rfl ht

end Theory

/-! ### The judgments -/

section Judgments

open George2011.Examples

/-- *Rupert knows which of his four students were admitted, but he doesn't know which weren't* is
reported as true where he has the complete list of those admitted. Every theory but Groenendijk and
Stokhof's allows for a sentence of this form to be true. -/
theorem rupert (t : Theory) :
    ex17.feature? "holds" = some "yes" ∧
      ((∃ (P : Bool → Set Bool) (K : SetRel Bool Bool) (w : Bool),
        t.Knows P K w ∧ ¬ t.Knows (fun x ↦ (P x)ᶜ) K w) ↔ t ≠ .gs) := by
  refine ⟨by decide, ?_, Theory.knows_and_not_knows_compl⟩
  rintro ⟨P, K, w, h⟩ rfl
  exact Theory.not_knows_and_not_knows_compl h

/-- A theory fits a judgment in the scenario where every caller is known, but not that they are all,
if it makes the sentence true exactly where the judgment does. -/
def FitsCallers (t : Theory) (d : Datum) : Prop :=
  t.predict .callers = .true ↔ d.feature? "holds" = some "yes"

instance (t : Theory) (d : Datum) : Decidable (FitsCallers t d) :=
  inferInstanceAs (Decidable (_ ↔ _))

/-- Janna and Red both know the one place with papers for sale, and neither knows that the other
place has none. Janna is judged to know where to buy a paper, and Red, who believes that the other
place has some, is judged not to. No theory fits both. -/
theorem janna_red (t : Theory) : ¬ (FitsCallers t ex33 ∧ FitsCallers t ex34) := by
  revert t
  decide

end Judgments

end KnowingWho
