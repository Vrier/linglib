module

public import Comparisons.FreeChoice
public import Comparisons.NegatedAttitudes
public import Comparisons.PluralDefinites
public import Comparisons.BathroomDisjunction
public import Lean.Data.Json

/-!
# The data of the explorer

The page that `scripts/gen_explorer_page.py` writes lets a reader set judgments and added assumptions
against the theories of a comparison. This file computes everything the page shows. The page looks
values up and compares them, and holds no theory of its own.

An `Exhibit` is a comparison put in one form. A *case* is a sentence in a scenario, each theory has an
outcome in each case, and a piece of `Evidence` says which outcomes in which cases it fits. The
outcomes are the `Theory.predict` of the comparison, which `Theory.outcome_eq_predict` there derives
from the models of the studies.

## Main definitions

* `Report`: what a reader may judge of a sentence in a scenario, and `Report.Fits`, the outcomes that
  each report fits. This link is an assumption of the explorer.
* `Evidence`, `Exhibit`: a published result, and a comparison with its assumptions and results.
* `Exhibit.toJson`: the outcomes and the fit of every theory with at most two added assumptions.
* `exhibits`: the four comparisons.

## Implementation notes

An added assumption acts on outcomes, as in `Linglib/Semantics/Outcome/Interaction.lean`. Where a
theorem shows that a theory's own model yields the result, `Exhibit.derived` names it. Every other
combination is a computation on the table and not a claim about the model.

A picture that the reader draws is a finite model, given by a bit mask, and `Exhibit.pictures` has the
scenario that each is in, decided from the definition of `Scenario.Holds`.
-/

@[expose] public section

namespace Explorer

open Lean (Json toJson Name)

/-! ### Judgments -/

/-- A judgment that a reader may give of a sentence in a scenario. -/
inductive Report where
  /-- The sentence is true. -/
  | true
  /-- The sentence is false. -/
  | false
  /-- The sentence is neither true nor false. -/
  | neither
  /-- The sentence can be called true and can be called false. -/
  | both
  /-- The sentence takes for granted something that is not so. -/
  | odd
  /-- The sentence is not simply true. -/
  | notTrue
  /-- The sentence is not simply false. -/
  | notFalse
  deriving DecidableEq, Repr

namespace Report

/-- The judgment in words. -/
def label : Report → String
  | true => "true"
  | false => "false"
  | neither => "neither true nor false"
  | both => "true in a way, false in a way"
  | odd => "odd, presupposes too much"
  | notTrue => "not simply true"
  | notFalse => "not simply false"

/-- The outcomes that a judgment fits. A truth-value gap and a presupposition failure without a value
both fit *neither true nor false*. -/
def Fits : Report → Outcome → Prop
  | true, o => o = .true
  | false, o => o = .false
  | neither, o => o.value = Bilattice.FOUR.U
  | both, o => o.value = Bilattice.FOUR.I
  | odd, o => o.defined = Bool.false
  | notTrue, o => o ≠ .true
  | notFalse, o => o ≠ .false

instance (r : Report) (o : Outcome) : Decidable (r.Fits o) := by
  cases r <;> unfold Fits <;> infer_instance

/-- The judgments offered, in order. -/
def all : List Report := [true, false, neither, both, odd, notTrue, notFalse]

end Report

/-- The outcomes, in the order that the page refers to them by. -/
def outcomes : List Outcome :=
  [.true, .false, .both, .gap, .failure Bilattice.FOUR.T, .failure Bilattice.FOUR.F,
    .failure Bilattice.FOUR.I, .failure Bilattice.FOUR.U]

theorem mem_outcomes : ∀ v d, (⟨v, d⟩ : Outcome) ∈ outcomes := by
  rintro ⟨v, f⟩ d
  revert v f d
  decide

/-! ### Exhibits -/

/-- How a theory stands to a piece of evidence. -/
inductive Fit where
  /-- It fits. -/
  | fits
  /-- It fits on a condition. -/
  | onlyIf (condition : String)
  /-- It does not fit. -/
  | clashes
  /-- The comparison does not say. -/
  | silent
  deriving DecidableEq

/-- A published result that bears on the theories. `C` are the cases. -/
structure Evidence (T C : Type) where
  /-- A few words to list it by. -/
  name : String
  /-- The sentence. -/
  sentence : String
  /-- Where it is reported, as a bibliography key and a place. -/
  source : String × String
  /-- What was reported. -/
  report : String
  /-- What fitting it takes, and what that rests on. -/
  bearing : String
  /-- The cases it is about. -/
  cases : List C
  /-- The declaration that states how the theories stand to it. -/
  proof : Name
  /-- How a theory with some additions stands to it. -/
  fit : T → List (Addition T C) → Fit

/-- A comparison in the form that the page shows. -/
structure Exhibit (T C : Type) where
  /-- The address of the exhibit on the page. -/
  id : String
  /-- The phenomenon. -/
  title : String
  /-- The namespace and file of the comparison. -/
  file : String
  /-- The theories, each with a name, a bibliography key and a line on what it says. -/
  theories : List (T × String × String × String)
  /-- The sentences, each with a gloss of its logical form and its cases, named by scenario. -/
  sentences : List (String × String × List (C × String))
  /-- The outcome of a theory in a case. -/
  predict : T → C → Outcome
  /-- The theorem that derives `predict` from the models. -/
  derivation : Name
  /-- What the derivation and the outcomes assume. -/
  assumed : List String
  /-- The assumptions that may be added. -/
  additions : List (Addition T C)
  /-- For an addition by name, the theories whose own model is proved to yield it. -/
  derived : List (T × String × Name)
  /-- The published results. -/
  evidence : List (Evidence T C)
  /-- The position of the scenario that each picture is in, by the picture's bit mask. -/
  pictures : List (Option ℕ)

namespace Exhibit

variable {T C : Type} (X : Exhibit T C)

/-- The outcome of a theory with some additions, in order. -/
def table (t : T) (as : List (Addition T C)) (c : C) : Outcome :=
  as.foldl (fun o a ↦ a.act c o) (X.predict t c)

/-- Evidence that some outcomes fit, in each of some cases. -/
def fitWhere (predict : T → C → Outcome) (req : List (C × (Outcome → Bool))) (t : T)
    (as : List (Addition T C)) : Fit :=
  if req.all fun (c, p) ↦ p (as.foldl (fun o a ↦ a.act c o) (predict t c)) then .fits else .clashes

/-- The cases. -/
def cases : List C := X.sentences.flatMap fun (_, _, cs) ↦ cs.map Prod.fst

/-- The combinations of at most two additions to a theory, by position. -/
def variants [DecidableEq T] (t : T) : List (List ℕ) :=
  let is := (X.additions.zipIdx.filter fun (a, _) ↦ t ∈ a.appliesTo).map Prod.snd
  [[]] ++ is.map ([·]) ++ is.flatMap fun i ↦ (is.filter (· ≠ i)).map ([i, ·])

/-- The exhibit for the page. -/
def toJson [DecidableEq T] [DecidableEq C] : Json :=
  let index (o : Outcome) : ℕ := outcomes.findIdx (· = o)
  let theoryIdx (t : T) : ℕ := (X.theories.map Prod.fst).findIdx (· = t)
  let caseIdx (c : C) : ℕ := X.cases.findIdx (· = c)
  let fitJson : Fit → Json
    | .fits => .str "fits"
    | .clashes => .str "clashes"
    | .silent => .str "silent"
    | .onlyIf s => .mkObj [("onlyIf", .str s)]
  .mkObj [("id", .str X.id), ("title", .str X.title), ("file", .str X.file),
    ("derivation", .str X.derivation.toString),
    ("assumed", Lean.toJson X.assumed),
    ("theories", .arr (X.theories.map fun (_, n, key, gist) ↦
      Json.mkObj [("name", .str n), ("key", .str key), ("says", .str gist)]).toArray),
    ("sentences", .arr (X.sentences.map fun (s, form, cs) ↦
      Json.mkObj [("text", .str s), ("form", .str form),
        ("cases", Lean.toJson (cs.map fun (c, _) ↦ caseIdx c)),
        ("scenarios", Lean.toJson (cs.map Prod.snd))]).toArray),
    ("additions", .arr (X.additions.map fun a ↦
      Json.mkObj [("name", .str a.name), ("source", .str a.source),
        ("suggested", Lean.toJson (a.suggestedFor.map theoryIdx)),
        ("derived", .arr ((X.derived.filter (·.2.1 = a.name)).map fun (t, _, n) ↦
          Json.mkObj [("theory", Lean.toJson (theoryIdx t)),
            ("proof", .str n.toString)]).toArray)]).toArray),
    ("evidence", .arr (X.evidence.map fun e ↦
      Json.mkObj [("name", .str e.name), ("sentence", .str e.sentence),
        ("key", .str e.source.1), ("place", .str e.source.2), ("report", .str e.report),
        ("bearing", .str e.bearing), ("cases", Lean.toJson (e.cases.map caseIdx)),
        ("proof", .str e.proof.toString)]).toArray),
    ("variants", .arr (X.theories.map fun (t, _) ↦
      Json.arr ((X.variants t).map fun is ↦
        let as := is.filterMap (X.additions[·]?)
        Json.mkObj [("add", Lean.toJson is),
          ("out", Lean.toJson (X.cases.map fun c ↦ index (X.table t as c))),
          ("fit", .arr (X.evidence.map fun e ↦ fitJson (e.fit t as)).toArray)]).toArray).toArray),
    ("pictures", Lean.toJson X.pictures)]

end Exhibit

/-- The number whose binary digits are the mask has a one in place `i`. -/
abbrev On {n : ℕ} (mask : ℕ) (i : Fin n) : Prop := mask.testBit i = true

/-- The position of the first scenario that holds. -/
def firstHolding (holds : List Bool) : Option ℕ :=
  let i := holds.findIdx (· = true)
  if i < holds.length then some i else none

/-! ### Assumptions about how outcomes are judged -/

section Additions

variable {T C : Type} (ts : List T)

/-- A truth-value gap is judged true. -/
def gapTrue : Addition T C where
  name := "gaps judged true"
  source := "a way of judging a gap that this page adds; not proposed for these theories in Linglib"
  act _ := .resolveGap true
  appliesTo := ts

/-- A truth-value gap is judged false. -/
def gapFalse : Addition T C where
  name := "gaps judged false"
  source := "a way of judging a gap that this page adds; not proposed for these theories in Linglib"
  act _ := .resolveGap false
  appliesTo := ts

/-- A sentence whose presupposition is not met is judged false. -/
def failureFalse : Addition T C where
  name := "presupposition failure judged false"
  source := "Bochvar's assertion operator; applied here by this page"
  act _ := .failureAsFalse
  appliesTo := ts

end Additions

/-! ### Bathroom disjunctions -/

section Bathroom

open BathroomDisjunction BathroomDisjunction.Theory

/-- What the rating experiment requires, from the verdict of the search. -/
def ratingFit (t : Theory) (as : List (Addition Theory Scenario)) : Fit :=
  match interactions.verdict t as with
  | .everyLink => .fits
  | .noLink => .clashes
  | .someLink ps => .onlyIf (" and ".intercalate
      (ps.map fun p ↦ s!"\"{p.2.describe}\" is rated above \"{p.1.describe}\""))

instance {E : Type} [Fintype E] [DecidableEq E] (b u : E → Prop) [DecidablePred b]
    [DecidablePred u] (s : Scenario) : Decidable (s.Holds b u) := by
  cases s <;> dsimp only [Scenario.Holds, ExistsUnique] <;> infer_instance

/-- The house with a place for each of six bathrooms, the first three upstairs, and one thing that is
never a bathroom. -/
def bathroomPicture (mask : ℕ) : Option ℕ :=
  firstHolding (interactions.scenarios.map fun (s, _) ↦
    decide (s.Holds (fun i : Fin 7 ↦ i.val < 6 ∧ On mask i) (fun i ↦ i.val < 3)))

/-- *Either there isn't a bathroom, or it is upstairs*. -/
def bathroom : Exhibit Theory Scenario where
  id := "bathroom"
  title := "Bathroom disjunctions"
  file := "Comparisons/BathroomDisjunction.lean"
  theories :=
    [(hofmann, "Hofmann", "hofmann-2025", "flat update with propositional contexts"),
      (elliott, "Elliott, plain", "elliott-2023", "bilateral update"),
      (elliottExh, "Elliott, exhaustive", "elliott-2023",
        "bilateral update, asserted exhaustively at the finest question"),
      (abneyKeshet, "Abney & Keshet", "abney-keshet-2025",
        "a plural pronoun that presupposes uniqueness"),
      (chatain, "Chatain", "chatain-2025", "choice functions, supervaluated")]
  sentences := [("Either there isn't a bathroom, or it is upstairs.", "", interactions.scenarios)]
  predict := Theory.predict
  derivation := ``outcome_eq_predict
  assumed := ["The pronoun ranges over all the bathrooms in the picture.",
    "Each sentence has the logical form its study gives it.",
    "Sentences about credit cards, umbrellas, sage plants and triangles are instances of the bathroom sentence.",
    "For Chatain, a sentence is judged true only if it is true under every choice function."]
  additions := interactions.additions
  derived :=
    [(hofmann, exhNegation.name, ``hofmann_exh_not),
      (elliott, exhNegation.name, ``Elliott2023.bathroomOutcomeExh_eq),
      (hofmann, exhElsewhere.name, ``isElsewhere_iff),
      (elliottExh, BathroomDisjunction.gapTrue.name, ``elliottExh_mixed_whetherSome),
      (elliottExh, BathroomDisjunction.gapFalse.name, ``elliottExh_mixed_whetherSomeNot)]
  evidence :=
    [{ name := "Triangles, rated"
       sentence := "Either there isn't a triangle, or it is blue."
       source := ("chatain-spector-gregorio-2024", "Experiment III")
       report := "With one blue triangle and one of another color, rated above a single triangle of another color and below two blue ones."
       bearing := "The link from outcomes to ratings follows the truth order. Nearly half of the participants were excluded."
       cases := [.oneElsewhere, .allUpstairs, .mixed]
       proof := ``fits_iff_of_strictMono
       fit := ratingFit },
      { name := "Sage plants"
        sentence := ElliottSudo2025.Examples.ex_14.primaryText
        source := ("elliott-sudo-2025", ElliottSudo2025.Examples.ex_14.source.paperLabel)
        report := "Acceptable, though every plant is one of several."
        bearing := "Fits where presuppositions are met with several bathrooms, all upstairs."
        cases := [.allUpstairs]
        proof := ``sagePlant_iff
        fit := Exhibit.fitWhere Theory.predict [(.allUpstairs, fun o ↦ o.defined)] },
      { name := "Credit cards"
        sentence := ElliottSudo2025.Examples.ex_71.primaryText
        source := ("elliott-sudo-2025", ElliottSudo2025.Examples.ex_71.source.paperLabel)
        report := "True where Gennaro has a card that he paid with and another that he did not."
        bearing := "Fits where the sentence is true, and not also false, with some bathrooms upstairs."
        cases := [.mixed]
        proof := ``creditCard_iff
        fit := Exhibit.fitWhere Theory.predict [(.mixed, fun o ↦ o = .true)] },
      { name := "Umbrellas"
        sentence := Elliott2023.Examples.ex_11b.primaryText
        source := ("elliott-2023", Elliott2023.Examples.ex_11b.source.paperLabel)
        report := "Conveys that Gabe forgot every umbrella of his."
        bearing := "Fits where the sentence is not simply true with some bathrooms upstairs. Elliott has both this and the credit cards if the question changes with the sentence, which one choice of assumptions here cannot show."
        cases := [.mixed]
        proof := ``umbrella_iff
        fit := Exhibit.fitWhere Theory.predict [(.mixed, fun o ↦ o ≠ .true)] }]
  pictures := (List.range 64).map bathroomPicture

end Bathroom

/-! ### Plural definites -/

section Plural

open PluralDefinites PluralDefinites.Theory

/-- The implicature theories count a sentence false only where its strengthened negation is true. -/
def falseByNegation : Addition Theory (Form × Scenario) where
  name := "false only where the strengthened negation is true"
  source := "how the gap is stated in the study of Magri"
  act c _ := kriz.predict c.1 c.2
  appliesTo := [magri, barLev]
  suggestedFor := [magri]

/-- The scenarios, named. -/
def pluralScenarios : List (Scenario × String) :=
  [(.all, "all of them"), (.mixed, "some, not all"), (.none, "none of them")]

instance {Atom : Type} (x : Finset Atom) (p : Atom → Prop) [DecidablePred p] (s : Scenario) :
    Decidable (s.Holds x p) := by
  cases s <;> dsimp only [Scenario.Holds] <;> infer_instance

/-- Four kids, of whom those in the mask laughed. -/
def pluralPicture (mask : ℕ) : Option ℕ :=
  firstHolding (pluralScenarios.map fun (s, _) ↦
    decide (s.Holds Finset.univ (On mask : Fin 4 → Prop)))

/-- *The kids laughed*, and its negation. -/
def plural : Exhibit Theory (Form × Scenario) where
  id := "plurals"
  title := "Plural definites"
  file := "Comparisons/PluralDefinites.lean"
  theories :=
    [(kriz, "Križ", "kriz-2016", "trivalent plural predication"),
      (krizSpector, "Križ & Spector", "kriz-spector-2021",
        "truth on every candidate interpretation"),
      (magri, "Magri", "magri-2014", "an implicature, by strengthening twice"),
      (barLev, "Bar-Lev", "bar-lev-2021", "an implicature, by innocent inclusion"),
      (guerriniWehbe, "Guerrini & Wehbe", "guerrini-wehbe-2025",
        "a presupposition, by presuppositional exhaustification")]
  sentences :=
    [("The kids laughed.", "", pluralScenarios.map fun (s, n) ↦ ((.plain, s), n)),
      ("The kids didn't laugh.", "negation above the plural",
        pluralScenarios.map fun (s, n) ↦ ((.negPlural, s), n)),
      ("The kids didn't laugh.", "the plural above negation",
        pluralScenarios.map fun (s, n) ↦ ((.pluralNeg, s), n))]
  predict t c := t.predict c.1 c.2
  derivation := ``outcome_eq_predict
  assumed := ["There are at least two kids, and worlds that keep them apart.",
    "For Magri and Bar-Lev, a sentence is false where its literal meaning is false, unless the assumption about negation is added.",
    "For Guerrini and Wehbe, no alternative is pruned, and the presupposition of the negated sentence is not accommodated below negation.",
    "Readings that tolerate exceptions are left out."]
  additions := [falseByNegation, gapTrue [kriz, krizSpector, magri, barLev],
    gapFalse [kriz, krizSpector, magri, barLev], failureFalse [guerriniWehbe]]
  derived := [(magri, falseByNegation.name, ``outcomeByNegation_eq_predict),
    (barLev, falseByNegation.name, ``outcomeByNegation_eq_predict)]
  evidence :=
    [{ name := "Triangles, positive"
       sentence := "The triangles are green."
       source := ("kriz-chemla-2015", "Table 2")
       report := "Judged neither completely true nor completely false where only some are green, in every test."
       bearing := "Fits where the sentence is neither true nor false. The task does not tell a gap from a presupposition failure."
       cases := [(.plain, .mixed)]
       proof := ``unembedded_all
       fit := Exhibit.fitWhere (fun t c ↦ t.predict c.1 c.2)
        [((.plain, .mixed), fun o ↦ Neither o)] },
      { name := "Triangles, negated"
        sentence := "The triangles are not green."
        source := ("kriz-chemla-2015", "Table 2")
        report := "Judged neither completely true nor completely false where only some are green, in both tests."
        bearing := "Read here with negation above the plural. With the plural above negation every theory fits."
        cases := [(.negPlural, .mixed)]
        proof := ``negation_iff
        fit := Exhibit.fitWhere (fun t c ↦ t.predict c.1 c.2)
          [((.negPlural, .mixed), fun o ↦ Neither o)] },
      { name := "Squares, negated"
        sentence := BarLev2021.Examples.ex_82b.primaryText
        source := ("bar-lev-2021", BarLev2021.Examples.ex_82b.source.paperLabel)
        report := "Only questionably neither true nor false where some but not all are red, while the positive sentence clearly is."
        bearing := "Taken here as a real contrast: fits where the positive sentence is neither true nor false and the negated one, with negation above the plural, is not. The judgment was reported as questionable, not as reversed."
        cases := [(.plain, .mixed), (.negPlural, .mixed)]
        proof := ``squares_iff
        fit := Exhibit.fitWhere (fun t c ↦ t.predict c.1 c.2)
          [((.plain, .mixed), fun o ↦ Neither o), ((.negPlural, .mixed), fun o ↦ ¬ Neither o)] }]
  pictures := (List.range 16).map pluralPicture

end Plural

/-! ### Neg-raising -/

section NegRaising

open NegatedAttitudes NegatedAttitudes.Theory

/-- The scenarios, named. -/
def attitudeScenarios : List (Scenario × String) :=
  [(.thinksSo, "he thinks she left"), (.thinksNot, "he thinks she didn't"),
    (.noOpinion, "he has no opinion")]

/-- Bill's beliefs, as the worlds in the mask out of four, in the first two of which Mary left. -/
def believes (mask : ℕ) : SetRel (Fin 4) (Fin 4) := {x | On mask x.2}

/-- The worlds where Mary left. -/
def maryLeft : Set (Fin 4) := {v | v.val < 2}

instance (mask : ℕ) (w : Fin 4) : Decidable (w ∈ (believes mask).core maryLeft) :=
  decidable_of_iff (∀ v : Fin 4, On mask v → v.val < 2) ⟨fun h v hv ↦ h v hv, fun h _ hv ↦ h hv⟩

instance (mask : ℕ) (w : Fin 4) : Decidable (w ∈ (believes mask).core maryLeftᶜ) :=
  decidable_of_iff (∀ v : Fin 4, On mask v → ¬ v.val < 2) ⟨fun h v hv ↦ h v hv, fun h _ hv ↦ h hv⟩

/-- The scenario of a set of belief worlds. Beliefs that no world satisfies are in none, as they are
inconsistent. -/
def attitudePicture (mask : ℕ) : Option ℕ :=
  if mask = 0 then none else
    let so := decide ((0 : Fin 4) ∈ (believes mask).core maryLeft)
    let not := decide ((0 : Fin 4) ∈ (believes mask).core maryLeftᶜ)
    firstHolding [so, not, !(so || not)]

/-- *Bill thinks that Mary left*, and its negation. -/
def negRaising : Exhibit Theory (Sentence × Scenario) where
  id := "neg-raising"
  title := "Neg-raising"
  file := "Comparisons/NegatedAttitudes.lean"
  theories :=
    [(gajewski, "Gajewski", "gajewski-2007", "a presupposition that Bill has an opinion"),
      (theiler, "Theiler, Roelofsen & Aloni", "theiler-etal-2019",
        "a presupposition stated for questions too"),
      (romoli, "Romoli", "romoli-2013b", "a scalar implicature that Bill has an opinion")]
  sentences :=
    [("Bill thinks that Mary left.", "", attitudeScenarios.map fun (s, n) ↦ ((.thinks, s), n)),
      ("Bill doesn't think that Mary left.", "",
        attitudeScenarios.map fun (s, n) ↦ ((.doesntThink, s), n))]
  predict t c := t.predict c.1 c.2
  derivation := ``outcome_eq_predict
  assumed := ["Bill's beliefs are consistent.",
    "For Romoli, a sentence is false where its literal meaning is false. The study counts the negated sentence as false where Bill has no opinion."]
  additions := [gapTrue [romoli], gapFalse [romoli], failureFalse [gajewski, theiler]]
  derived := []
  evidence :=
    [{ name := "Two attitudes, one negation"
       sentence := Gajewski2007.Examples.ex_97a.primaryText ++ ". / *" ++
        Gajewski2007.Examples.ex_97b.primaryText ++ "."
       source := ("gajewski-2007", "(97)")
       report := "The first is acceptable and the second is not."
       bearing := "Assumes that a strict polarity item is acceptable exactly in an anti-additive environment. Romoli is taken without a further assumption about presupposition. Not worked out for Theiler, Roelofsen and Aloni."
       cases := []
       proof := ``stack_iff
       fit t _ := match t with
        | gajewski => .fits
        | romoli => .clashes
        | theiler => .silent }]
  pictures := (List.range 16).map attitudePicture

end NegRaising

/-! ### Free choice -/

section Permission

open FreeChoice FreeChoice.Theory

/-- The scenarios, named. -/
def permissionScenarios : List (Scenario × String) :=
  [(.neither, "neither allowed"), (.justOne, "just one allowed"),
    (.each, "each, not both together"), (.together, "both together allowed")]

/-- What is allowed, as the worlds in the mask out of four: nothing is eaten, cake, ice cream, or
both. -/
def allows (mask : ℕ) : SetRel (Fin 4) (Fin 4) := {x | On mask x.2}

/-- The worlds where the thing in place `i` is eaten. -/
def eaten (i : ℕ) : Set (Fin 4) := {v | v.val.testBit i = true}

instance (mask : ℕ) (w : Fin 4) (i : ℕ) : Decidable (w ∈ (allows mask).preimage (eaten i)) :=
  decidable_of_iff (∃ v : Fin 4, v.val.testBit i = true ∧ On mask v) Iff.rfl

instance (mask : ℕ) (w : Fin 4) (i j : ℕ) :
    Decidable (w ∈ (allows mask).preimage (eaten i ∩ eaten j)) :=
  decidable_of_iff (∃ v : Fin 4, (v.val.testBit i = true ∧ v.val.testBit j = true) ∧ On mask v)
    Iff.rfl

instance (mask : ℕ) (w : Fin 4) (s : Scenario) :
    Decidable (s.Holds (allows mask) (eaten 0) (eaten 1) w) := by
  cases s <;> dsimp only [Scenario.Holds] <;> infer_instance

/-- The scenario of a set of permitted worlds. -/
def permissionPicture (mask : ℕ) : Option ℕ :=
  firstHolding (permissionScenarios.map fun (s, _) ↦
    decide (s.Holds (allows mask) (eaten 0) (eaten 1) 0))

/-- *You may have cake or ice cream*, and its negation. -/
def freeChoice : Exhibit Theory (Sentence × Scenario) where
  id := "free-choice"
  title := "Free choice"
  file := "Comparisons/FreeChoice.lean"
  theories :=
    [(fox, "Fox", "fox-2007", "exhaustification, twice"),
      (barLevFox, "Bar-Lev & Fox", "bar-lev-fox-2020", "exhaustification with innocent inclusion"),
      (delPinalEtAl, "Del Pinal, Bassi & Sauerland", "delpinal-bassi-sauerland-2024",
        "presuppositional exhaustification"),
      (aloni, "Aloni", "aloni-2022", "neglect of the empty state")]
  sentences :=
    [("You may have cake or ice cream.", "",
        permissionScenarios.map fun (s, n) ↦ ((.may, s), n)),
      ("You may not have cake or ice cream.", "",
        permissionScenarios.map fun (s, n) ↦ ((.mayNot, s), n))]
  predict t c := t.predict c.1 c.2
  derivation := ``outcome_eq_predict
  assumed := ["Permission for cake and permission for ice cream are independent of one another.",
    "For Fox and for Bar-Lev and Fox, a sentence is false where its literal meaning is false.",
    "\"You may have cake and ice cream\" is a relevant alternative for Fox and for Bar-Lev and Fox, and not for Del Pinal, Bassi and Sauerland."]
  additions := [gapTrue [fox, barLevFox, aloni], gapFalse [fox, barLevFox, aloni],
    failureFalse [delPinalEtAl]]
  derived := []
  evidence :=
    [{ name := "Permission"
       sentence := BarLevFox2020.Examples.ex_1.primaryText
       source := ("bar-lev-fox-2020", BarLevFox2020.Examples.ex_1.source.paperLabel)
       report := "Conveys that Mary is allowed ice cream and that she is allowed cake."
       bearing := "Fits where the sentence is not simply true unless each is allowed."
       cases := [(.may, .neither), (.may, .justOne)]
       proof := ``inferences
       fit := Exhibit.fitWhere (fun t c ↦ t.predict c.1 c.2)
        [((.may, .neither), fun o ↦ o ≠ .true), ((.may, .justOne), fun o ↦ o ≠ .true)] },
      { name := "Prohibition"
        sentence := BarLevFox2020.Examples.ex_6.primaryText
        source := ("bar-lev-fox-2020", BarLevFox2020.Examples.ex_6.source.paperLabel)
        report := "Conveys that John is allowed neither."
        bearing := "Fits where the sentence is true if neither is allowed and not simply true otherwise."
        cases := permissionScenarios.map fun (s, _) ↦ (.mayNot, s)
        proof := ``inferences
        fit := Exhibit.fitWhere (fun t c ↦ t.predict c.1 c.2)
          [((.mayNot, .neither), fun o ↦ o = .true), ((.mayNot, .justOne), fun o ↦ o ≠ .true),
            ((.mayNot, .each), fun o ↦ o ≠ .true), ((.mayNot, .together), fun o ↦ o ≠ .true)] }]
  pictures := (List.range 16).map permissionPicture

end Permission

/-! ### The page -/

/-- Everything that the page shows. -/
def json : Json :=
  .mkObj [("outcomes", Lean.toJson (outcomes.map Outcome.describe)),
    ("reports", .arr (Report.all.map fun r ↦
      Json.mkObj [("label", .str r.label),
        ("fits", Lean.toJson (outcomes.map fun o ↦ decide (r.Fits o)))]).toArray),
    ("exhibits", .arr #[bathroom.toJson, plural.toJson, negRaising.toJson, freeChoice.toJson])]

/-! ### Agreement with the comparisons

The evidence is entered above as conditions on outcomes. These check it against the theorems that it
cites, for the theories without additions. The ratings are left out, as their fit is computed by the
search of `Linglib/Semantics/Outcome/Interaction.lean` and not entered here. -/

section Agreement

theorem bathroom_evidence : ((bathroom.evidence.drop 1).map fun e ↦
    (bathroom.theories.map Prod.fst).filter fun t ↦ e.fit t [] = .fits) =
      [[.hofmann, .elliott, .elliottExh, .chatain], [.hofmann],
        [.elliott, .elliottExh, .abneyKeshet, .chatain]] := by
  decide

theorem plural_evidence : (plural.evidence.map fun e ↦
    (plural.theories.map Prod.fst).filter fun t ↦ e.fit t [] = .fits) =
      [[.kriz, .krizSpector, .magri, .barLev, .guerriniWehbe],
        [.kriz, .krizSpector, .guerriniWehbe], [.magri, .barLev]] := by
  decide

theorem freeChoice_evidence : ∀ e ∈ freeChoice.evidence, ∀ t, e.fit t [] = .fits := by
  decide

end Agreement

end Explorer
