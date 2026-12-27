module

public import Comparisons.FreeChoice
public import Comparisons.NegatedAttitudes
public import Comparisons.PluralDefinites
public import Comparisons.BathroomAlternatives
public import Comparisons.DefiniteDescriptions
public import Comparisons.KnowingWho
public import Comparisons.PresuppositionProjection
public import Lean.Data.Json

/-!
# The data of the explorer

`scripts/gen_explorer_page.py` writes two views for each comparison: a summary of its theories, predictions
and judgments, and its definitions and theorems. This file computes the tables and names the declarations. The script looks
values up and compares them, and holds no theory of its own.

An `Exhibit` is a comparison put in one form. A *case* is a sentence in a scenario, each theory has an
outcome in each case, and a piece of `Evidence` says which outcomes in which cases it fits. The
outcomes are the `Theory.predict` of the comparison, which `Theory.outcome_eq_predict` there derives
from the models of the studies.

## Main definitions

* `Analysis`, `Evidence`, `Exhibit`: a theory with its truth conditions, a published result, and a
  comparison with its assumptions and results.
* `Exhibit.toJson`: the outcomes and the fit of every theory, alone and with each added assumption.
* `bathroom`, `plural`, `definite`, `projection`, `negRaising`, `freeChoice`, `knowingWho`: the seven
  comparisons.

## Implementation notes

An added assumption acts on outcomes, as in `Linglib/Semantics/Outcome/Interaction.lean`. Where a
theorem shows that a theory's own model yields the result, `Exhibit.derived` names it. Every other
combination is a computation on the table and not a claim about the model.

The truth conditions of an `Analysis` are in words. They paraphrase the theorem that it names, and Lean
does not check the paraphrase.
-/

@[expose] public section

namespace Explorer

open Lean (Json toJson Name)

/-! ### Exhibits -/

/-- The outcomes, in the order that the page refers to them by. -/
def outcomes : List Outcome :=
  [.true, .false, .both, .gap, .failure Bilattice.FOUR.T, .failure Bilattice.FOUR.F,
    .failure Bilattice.FOUR.I, .failure Bilattice.FOUR.U]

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

/-- A theory as the page describes it. -/
structure Analysis (T : Type) where
  /-- The theory. -/
  theory : T
  /-- What it is called. -/
  name : String
  /-- The bibliography key of its source. -/
  key : String
  /-- What it derives the readings from. -/
  source : String
  /-- When sentences are defined, true and false on it, each with what is described. -/
  conditions : List (String × String)
  /-- The definitions that state it, from the study's own to the outcome of each sentence. -/
  definitions : List Name
  /-- The theorem that the conditions paraphrase. -/
  proof : Name

/-- A comparison in the form that the page shows. -/
structure Exhibit (T C : Type) where
  /-- The address of the exhibit on the page. -/
  id : String
  /-- The phenomenon. -/
  title : String
  /-- The namespace and file of the comparison. -/
  file : String
  /-- What the theories disagree about. -/
  issue : String
  /-- The theories. -/
  theories : List (Analysis T)
  /-- The sentences, each with a gloss of its logical form and its cases, named by scenario. -/
  sentences : List (String × String × List (C × String))
  /-- The definition of when each scenario holds, and the theorem that exactly one does. -/
  scenarios : Name × Name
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
  /-- What is proved of the theories beyond the table, each with the theorem. -/
  results : List (String × Name)
  /-- What bears on the theories and is not covered. -/
  missing : List String

namespace Exhibit

variable {T C : Type} (X : Exhibit T C)

/-- The outcome of a theory with some additions, in order. -/
def table (t : T) (as : List (Addition T C)) (c : C) : Outcome :=
  as.foldl (fun o a ↦ a.act c o) (X.predict t c)

/-- Evidence that the outcomes of a theory with some additions fit on a condition. -/
def fitIf (predict : T → C → Outcome) (ok : (C → Outcome) → Bool) (t : T)
    (as : List (Addition T C)) : Fit :=
  if ok fun c ↦ as.foldl (fun o a ↦ a.act c o) (predict t c) then .fits else .clashes

/-- Evidence that some outcomes fit, in each of some cases. -/
def fitWhere (predict : T → C → Outcome) (req : List (C × (Outcome → Bool))) (t : T)
    (as : List (Addition T C)) : Fit :=
  fitIf predict (fun o ↦ req.all fun (c, p) ↦ p (o c)) t as

/-- The cases. -/
def cases : List C := X.sentences.flatMap fun (_, _, cs) ↦ cs.map Prod.fst

/-- A theory without additions, and with each that applies to it, by position. -/
def variants [DecidableEq T] (t : T) : List (List ℕ) :=
  [] :: (X.additions.zipIdx.filter fun (a, _) ↦ t ∈ a.appliesTo).map ([·.2])

/-- The exhibit for the page. -/
def toJson [DecidableEq T] [DecidableEq C] : Json :=
  let index (o : Outcome) : ℕ := outcomes.findIdx (· = o)
  let theoryIdx (t : T) : ℕ := (X.theories.map (·.theory)).findIdx (· = t)
  let caseIdx (c : C) : ℕ := X.cases.findIdx (· = c)
  let fitJson : Fit → Json
    | .fits => .str "fits"
    | .clashes => .str "clashes"
    | .silent => .str "silent"
    | .onlyIf s => .mkObj [("onlyIf", .str s)]
  .mkObj [("id", .str X.id), ("title", .str X.title), ("file", .str X.file),
    ("issue", .str X.issue), ("missing", Lean.toJson X.missing),
    ("results", .arr (X.results.map fun (text, n) ↦
      Json.mkObj [("text", .str text), ("proof", .str n.toString)]).toArray),
    ("derivation", .str X.derivation.toString),
    ("scenarios", Lean.toJson [X.scenarios.1.toString, X.scenarios.2.toString]),
    ("assumed", Lean.toJson X.assumed),
    ("theories", .arr (X.theories.map fun a ↦
      Json.mkObj [("name", .str a.name), ("key", .str a.key), ("source", .str a.source),
        ("conditions", Lean.toJson (a.conditions.map fun (what, c) ↦ [what, c])),
        ("definitions", Lean.toJson (a.definitions.map toString)),
        ("proof", .str a.proof.toString)]).toArray),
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
    ("variants", .arr (X.theories.map fun ⟨t, _, _, _, _, _, _⟩ ↦
      Json.arr ((X.variants t).map fun is ↦
        let as := is.filterMap (X.additions[·]?)
        Json.mkObj [("add", Lean.toJson is),
          ("out", Lean.toJson (X.cases.map fun c ↦ index (X.table t as c))),
          ("fit", .arr (X.evidence.map fun e ↦ fitJson (e.fit t as)).toArray)]).toArray).toArray)]

end Exhibit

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

/-- *Either there isn't a bathroom, or it is upstairs*. -/
def bathroom : Exhibit Theory Scenario where
  id := "bathroom"
  title := "Bathroom disjunctions"
  file := "Comparisons/BathroomDisjunction.lean"
  issue := "Whether the pronoun has existential or universal force, and whether it presupposes uniqueness, when there are several bathrooms."
  theories :=
    [{ theory := hofmann
       name := "Hofmann"
       key := "hofmann-2025"
       source := "flat update with propositional contexts"
       conditions :=
         [("true iff", "there is no bathroom, or some bathroom is upstairs"),
          ("false iff", "otherwise")]
       definitions := [``Hofmann2025.thereIsntOr,
         ``Hofmann2025.bathroomOutcome]
       proof := ``outcome_eq },
      { theory := elliott
        name := "Elliott (plain)"
        key := "elliott-2023"
        source := "bilateral update, with separate positive and negative extensions"
        conditions :=
          [("true iff", "there is no bathroom, or some bathroom is upstairs"),
           ("false iff", "some bathroom isn't upstairs, so it can be true and false at once")]
        definitions := [``Elliott2023.donkey,
          ``Elliott2023.bathroomOutcome]
        proof := ``outcome_eq },
      { theory := elliottExh
        name := "Elliott (exhaustive)"
        key := "elliott-2023"
        source := "bilateral update, asserted exhaustively at the question that distinguishes every world"
        conditions :=
          [("true iff", "every bathroom is upstairs, or there is none"),
           ("false iff", "there is a bathroom, and none is upstairs")]
        definitions := [``Elliott2023.exhAssert,
          ``Elliott2023.bathroomOutcomeExh]
        proof := ``outcome_eq },
      { theory := abneyKeshet
        name := "Abney & Keshet"
        key := "abney-keshet-2025"
        source := "a summation pronoun that presupposes uniqueness, with truth and felicity independent"
        conditions :=
          [("defined iff", "there is at most one bathroom"),
           ("true iff", "every bathroom is upstairs, or there is none"),
           ("false iff", "otherwise")]
        definitions := [``AbneyKeshet2025.bathroom143,
          ``AbneyKeshet2025.bathroomOutcome]
        proof := ``outcome_eq },
      { theory := chatain
        name := "Chatain"
        key := "chatain-2025"
        source := "choice functions over a witness set, supervaluated"
        conditions :=
          [("true iff", "every bathroom is upstairs, or there is none"),
           ("false iff", "there is a bathroom, and none is upstairs")]
        definitions := [``Chatain2025.antecedent,
          ``Chatain2025.clause,
          ``Chatain2025.bathroomOutcome]
        proof := ``outcome_eq }]
  sentences := [("Either there isn't a bathroom, or it is upstairs.", "", interactions.scenarios)]
  predict := Theory.predict
  scenarios := (``Scenario.Holds, ``existsUnique_holds)
  derivation := ``outcome_eq_predict
  assumed := ["The pronoun ranges over all the bathrooms of the scenario.",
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
  results :=
    [("Elliott's strengthening of a sentence against its negation has no effect in Hofmann's theory.",
        ``hofmann_exh_not),
      ("Strengthened against *there is a bathroom, and it isn't upstairs* instead, Hofmann's theory has Chatain's outcomes in every model.",
        ``outcome_hofmannExh_eq_chatain),
      ("That alternative can be innocently excluded if alternatives obey Atomicity (Trinh and Haida). What is excluded there is *there is a bathroom, and it is downstairs*.",
        ``BathroomAlternatives.downstairs_mem_IE),
      ("Without Atomicity it has a symmetric alternative and cannot be excluded.",
        ``BathroomAlternatives.isntUpstairs_notMem_IE)]
  missing :=
    ["The reversed disjunction, the negated disjunction and the conditional.",
      "Elliott's exhaustive assertion at a coarser question, which can make the mixed scenario true or false."]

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

/-- *The kids laughed*, and its negation. -/
def plural : Exhibit Theory (Form × Scenario) where
  id := "plurals"
  title := "Plural definites"
  file := "Comparisons/PluralDefinites.lean"
  issue := "Whether homogeneity is a truth-value gap, an implicature or a presupposition. The positive sentence does not decide between the first two, and the negated one does."
  theories :=
    [{ theory := kriz
       name := "Križ"
       key := "kriz-2016"
       source := "trivalent plural predication, whose third value is not a presupposition failure"
       conditions :=
         [("true iff", "all of the kids laughed"),
          ("false iff", "none did"),
          ("negation", "swaps the two")]
       definitions := [``Plurality.barePlural,
         ``PluralDefinites.Kriz2016.pluralOutcome,
         ``PluralDefinites.Kriz2016.notPluralOutcome]
       proof := ``PluralDefinites.Kriz2016.pluralOutcome_eq },
      { theory := krizSpector
        name := "Križ & Spector"
        key := "kriz-spector-2021"
        source := "underspecification: a set of candidate interpretations, narrowed by the issue"
        conditions :=
          [("true iff", "every candidate is true, so all of the kids laughed"),
           ("false iff", "every candidate is false, so none did"),
           ("negation", "applies within each candidate")]
        definitions := [``KrizSpector2021.TrueOnAll,
          ``PluralDefinites.KrizSpector2021.pluralOutcome,
          ``PluralDefinites.KrizSpector2021.notPluralOutcome]
        proof := ``PluralDefinites.KrizSpector2021.pluralOutcome_eq },
      { theory := magri
        name := "Magri"
        key := "magri-2014"
        source := "an existential literal meaning, strengthened twice over a non-transitive scale"
        conditions :=
          [("literally", "some of the kids laughed"),
           ("true iff", "all of them did, once strengthened"),
           ("false iff", "none did, by the literal meaning"),
           ("negation", "has no strengthening to add, so the negated sentence is false once some did")]
        definitions := [``Magri2014.strengthened,
          ``PluralDefinites.Magri2014.pluralOutcome,
          ``PluralDefinites.Magri2014.notPluralOutcome]
        proof := ``PluralDefinites.Magri2014.pluralOutcome_eq },
      { theory := barLev
        name := "Bar-Lev"
        key := "bar-lev-2021"
        source := "an existential literal meaning, exhaustified by innocent inclusion of subdomain alternatives"
        conditions :=
          [("literally", "some of the kids laughed"),
           ("true iff", "all of them did, once exhaustified"),
           ("false iff", "none did, by the literal meaning"),
           ("negation", "has no strengthening to add, so the negated sentence is false once some did")]
        definitions := [``PluralDefinites.BarLev2021.pluralOutcome,
          ``PluralDefinites.BarLev2021.notPluralOutcome]
        proof := ``PluralDefinites.BarLev2021.pluralOutcome_eq },
      { theory := guerriniWehbe
        name := "Guerrini & Wehbe"
        key := "guerrini-wehbe-2025"
        source := "presuppositional exhaustification of an existential meaning"
        conditions :=
          [("defined iff", "all of the kids laughed or none did"),
           ("true iff", "all did"),
           ("negation", "leaves the presupposition in place")]
        definitions := [``GuerriniWehbe2025.pexPlural,
          ``PluralDefinites.GuerriniWehbe2025.pluralOutcome,
          ``PluralDefinites.GuerriniWehbe2025.notPluralOutcome]
        proof := ``PluralDefinites.GuerriniWehbe2025.pluralOutcome_eq }]
  sentences :=
    [("The kids laughed.", "", pluralScenarios.map fun (s, n) ↦ ((.plain, s), n)),
      ("The kids didn't laugh.", "negation above the plural",
        pluralScenarios.map fun (s, n) ↦ ((.negPlural, s), n)),
      ("The kids didn't laugh.", "the plural above negation",
        pluralScenarios.map fun (s, n) ↦ ((.pluralNeg, s), n))]
  predict t c := t.predict c.1 c.2
  scenarios := (``Scenario.Holds, ``existsUnique_holds)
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
  results :=
    [("If a sentence is false only where its strengthened negation is true, Magri's and Bar-Lev's theories have the outcomes of Križ's throughout.",
        ``outcomeByNegation_eq_predict),
      ("A non-maximal reading of the negated sentence, with negation above the plural, exists for Križ and for Križ and Spector under a suitable issue, and for no choice of alternatives for Bar-Lev or for Guerrini and Wehbe.",
        ``nonMaximal_negation)]
  missing :=
    ["Other embeddings, such as *all*, *no* and *exactly two*, on which Križ and Chemla have results.",
      "How homogeneity projects, which is what would tell a gap from a presupposition failure.",
      "How the positive sentence depends on the issue."]

end Plural

/-! ### Definite descriptions -/

section Definite

open DefiniteDescriptions DefiniteDescriptions.Theory BeaverKrahmer2001.Examples

/-- The scenarios, named. -/
def kingScenarios : List (Scenario × String) :=
  [(.noKing, "no king"), (.bald, "one king, bald"), (.notBald, "one king, not bald"),
    (.several, "several kings")]

/-- *The king is bald*, and its negation. -/
def definite : Exhibit Theory (Form × Scenario) where
  id := "definites"
  title := "Definite descriptions"
  file := "Comparisons/DefiniteDescriptions.lean"
  issue := "Whether existence and uniqueness are asserted or presupposed, and whether an assertion operator takes the difference away."
  theories :=
    [{ theory := russell
       name := "Russell"
       key := "russell-1905"
       source := "a quantifier that asserts existence and uniqueness"
       conditions :=
         [("true iff", "there is exactly one king, and he is bald"),
          ("false iff", "otherwise"),
          ("negation", "takes scope above the definite or below it")]
       definitions := [``Quantifier.Det.the,
         ``DefiniteDescriptions.Theory.outcome]
       proof := ``DefiniteDescriptions.Theory.outcome_eq_predict },
      { theory := strawson
        name := "Strawson"
        key := "strawson-1950"
        source := "a definite that presupposes existence and uniqueness"
        conditions :=
          [("defined iff", "there is exactly one king"),
           ("true iff", "he is bald"),
           ("negation", "leaves the presupposition in place, on either scope")]
        definitions := [``Definite.unique,
          ``DefiniteDescriptions.presup,
          ``DefiniteDescriptions.Theory.outcome]
        proof := ``presup_eq_true_iff },
      { theory := strawsonAssert
        name := "Strawson (with assertion)"
        key := "bochvar-1938"
        source := "Strawson's definite, with Bochvar's assertion operator on its clause"
        conditions :=
          [("true iff", "there is exactly one king, and he is bald"),
           ("false iff", "otherwise"),
           ("negation", "above the operator is true without a king")]
        definitions := [``DefiniteDescriptions.presup,
          ``DefiniteDescriptions.Theory.outcome]
        proof := ``outcome_strawsonAssert }]
  sentences :=
    [("The king is bald.", "", kingScenarios.map fun (s, n) ↦ ((.plain, s), n)),
      ("The king isn't bald.", "negation above the definite",
        kingScenarios.map fun (s, n) ↦ ((.negDef, s), n)),
      ("The king isn't bald.", "the definite above negation",
        kingScenarios.map fun (s, n) ↦ ((.defNeg, s), n))]
  predict t c := t.predict c.1 c.2
  scenarios := (``Scenario.Holds, ``existsUnique_holds)
  derivation := ``outcome_eq_predict
  assumed := ["Neither Russell nor Strawson has a study in Linglib. Russell's theory is read off the library's quantifier *the*, and Strawson's off its uniqueness definite.",
    "The definite is evaluated against all the kings there are, with no domain restriction."]
  additions := [failureFalse [strawson]]
  derived := []
  evidence :=
    [{ name := "Denial"
       sentence := ex_27.primaryText
       source := ("beaver-krahmer-2001", ex_27.source.paperLabel)
       report := "Acceptable."
       bearing := "Fits where the negated sentence is true without a king on one of its two forms."
       cases := [(.negDef, .noKing), (.defNeg, .noKing)]
       proof := ``denial_iff
       fit := Exhibit.fitIf (fun t c ↦ t.predict c.1 c.2) fun o ↦
        o (.negDef, .noKing) = .true ∨ o (.defNeg, .noKing) = .true }]
  results :=
    [("Strawson's theory with the assertion operator on the clause of the definite is Russell's theory, on every form and in every model.",
        ``outcome_strawsonAssert),
      ("Russell's and Strawson's theories differ exactly where there is no king or there are several, whatever the form.",
        ``separates_russell_strawson_iff)]
  missing :=
    ["Whether *the king is bald* is false or neither without a king. Linglib has no judgment on it.",
      "Familiarity theories, and definites that covary."]

end Definite

/-! ### Presupposition projection -/

section Projection

open PresuppositionProjection PresuppositionProjection.Theory

/-- The scenarios, named. -/
def sonScenarios : List (Scenario × String) :=
  [(.noSon, "no son"), (.bald, "a son, bald"), (.notBald, "a son, not bald")]

/-- The judgment on a sentence of the same form, and which theories it fits. -/
def projectionEvidence (name : String) (φ : Sentence) (report : String) :
    Evidence Theory (Sentence × Scenario) where
  name := name
  sentence := (reported φ).primaryText
  source := ((reported φ).source.bibkey, (reported φ).source.paperLabel)
  report := report
  bearing := "Assumes that a compound is acceptable iff it does not presuppose what one of its parts says."
  cases := [(φ, .noSon)]
  proof := ``not_exists_fits
  fit := Exhibit.fitIf (fun t c ↦ t.predict c.1 c.2) fun o ↦
    (reported φ).judgment = .acceptable ↔ (o (φ, .noSon)).defined

/-- *The king has a son, and the king's son is bald*, and three more compounds. -/
def projection : Exhibit Theory (Sentence × Scenario) where
  id := "projection"
  title := "Presupposition projection"
  file := "Comparisons/PresuppositionProjection.lean"
  issue := "Whether a presupposition is filtered by material on its left only, on either side, or not at all, and whether conjunction and disjunction are alike in this."
  theories :=
    [{ theory := bochvar
       name := "Bochvar"
       key := "bochvar-1938"
       source := "the weak tables: a failure anywhere is a failure of the whole"
       conditions :=
         [("defined iff", "both parts are")]
       definitions := [``Trivalent.meetWeak,
         ``Trivalent.joinWeak]
       proof := ``PresuppositionProjection.Theory.outcome_eq_predict },
      { theory := peters
        name := "Peters"
        key := "peters-1979"
        source := "the middle tables, evaluated from left to right"
        conditions :=
          [("defined iff", "both parts are, or a part to the left that is defined settles the value")]
        definitions := [``Trivalent.meetMiddle,
          ``Trivalent.joinMiddle]
        proof := ``PresuppositionProjection.Theory.outcome_eq_predict },
      { theory := kleene
        name := "Kleene"
        key := "kleene-1952"
        source := "the strong tables, evaluated symmetrically"
        conditions :=
          [("defined iff", "both parts are, or either part settles the value")]
        definitions := [``PresuppositionProjection.Theory.conj,
          ``PresuppositionProjection.Theory.disj]
        proof := ``PresuppositionProjection.Theory.outcome_eq_predict }]
  sentences :=
    [("The king has a son, and the king's son is bald.", "presupposition on the right",
        sonScenarios.map fun (s, n) ↦ ((.sonAnd, s), n)),
      ("The king's son is bald, and the king has a son.", "presupposition on the left",
        sonScenarios.map fun (s, n) ↦ ((.andSon, s), n)),
      ("The king has no son, or the king's son is bald.", "presupposition on the right",
        sonScenarios.map fun (s, n) ↦ ((.noSonOr, s), n)),
      ("The king's son is bald, or the king has no son.", "presupposition on the left",
        sonScenarios.map fun (s, n) ↦ ((.orNoSon, s), n))]
  predict t c := t.predict c.1 c.2
  scenarios := (``Scenario.Holds, ``existsUnique_holds)
  derivation := ``outcome_eq_predict
  assumed := ["The king has at most one son.",
    "The judgments are on sentences of the same form with other words. In two of them the presupposition is a pronoun's, taken to presuppose a bathroom as *the bathroom* would.",
    "The tables have no studies of their own and are the library's connectives."]
  additions := [failureFalse [bochvar, peters, kleene]]
  derived := []
  evidence :=
    [projectionEvidence "Conjunction, right" .sonAnd "Acceptable.",
      projectionEvidence "Conjunction, left" .andSon
        "Unacceptable. The source calls the second conjunct redundant.",
      projectionEvidence "Disjunction, right" .noSonOr "Acceptable.",
      projectionEvidence "Disjunction, left" .orNoSon "Acceptable."]
  results :=
    [("None of the three tables fits all four judgments.", ``not_exists_fits),
      ("Peters's conjunction with Kleene's disjunction fits them all, so conjunction would be asymmetric and disjunction symmetric.",
        ``fits_mixed)]
  missing :=
    ["Karttunen's and Heim's theories, on which a sentence is tested against a context. Peters's table gives their predictions here only if admittance is taken world by world.",
      "Conditionals, except as the disjunction with *no son* taken materially.",
      "Quantified sentences."]

end Projection

/-! ### Neg-raising -/

section NegRaising

open NegatedAttitudes NegatedAttitudes.Theory

/-- The scenarios, named. -/
def attitudeScenarios : List (Scenario × String) :=
  [(.thinksSo, "he thinks she left"), (.thinksNot, "he thinks she didn't"),
    (.noOpinion, "he has no opinion")]

/-- *Bill thinks that Mary left*, and its negation. -/
def negRaising : Exhibit Theory (Sentence × Scenario) where
  id := "neg-raising"
  title := "Neg-raising"
  file := "Comparisons/NegatedAttitudes.lean"
  issue := "Whether the excluded middle is presupposed or is an implicature. The two part where Bill has no opinion."
  theories :=
    [{ theory := gajewski
       name := "Gajewski"
       key := "gajewski-2007"
       source := "a presupposition of *think*, the excluded middle, which projects through negation"
       conditions :=
         [("defined iff", "Bill thinks that she left, or thinks that she did not"),
          ("true iff", "he thinks that she left"),
          ("negation", "leaves the presupposition in place")]
       definitions := [``NegRaising.box,
         ``NegatedAttitudes.Gajewski2007.thinkOutcome,
         ``NegatedAttitudes.Gajewski2007.notThinkOutcome]
       proof := ``NegatedAttitudes.Gajewski2007.thinkOutcome_eq },
      { theory := theiler
        name := "Theiler, Roelofsen & Aloni"
        key := "theiler-etal-2019"
        source := "an excluded-middle presupposition stated for declarative and interrogative complements alike"
        conditions :=
          [("defined iff", "Bill thinks that she left, or thinks that she did not"),
           ("true iff", "he thinks that she left"),
           ("negation", "leaves the presupposition in place")]
        definitions := [``NegRaising.ofModalBase,
          ``NegatedAttitudes.TheilerEtAl2019.thinkOutcome,
          ``NegatedAttitudes.TheilerEtAl2019.notThinkOutcome]
        proof := ``NegatedAttitudes.TheilerEtAl2019.thinkOutcome_eq_gajewski },
      { theory := romoli
        name := "Romoli"
        key := "romoli-2013b"
        source := "a scalar implicature, with the excluded middle as an alternative"
        conditions :=
          [("true iff", "Bill thinks that she left"),
           ("false iff", "he does not"),
           ("negation", "literally true if he does not think so, and strengthened to his thinking that she did not")]
        definitions := [``Romoli2013b.exhNot,
          ``NegatedAttitudes.Romoli2013b.thinkOutcome,
          ``NegatedAttitudes.Romoli2013b.notThinkOutcome]
        proof := ``NegatedAttitudes.Romoli2013b.notThinkOutcome_eq }]
  sentences :=
    [("Bill thinks that Mary left.", "", attitudeScenarios.map fun (s, n) ↦ ((.thinks, s), n)),
      ("Bill doesn't think that Mary left.", "",
        attitudeScenarios.map fun (s, n) ↦ ((.doesntThink, s), n))]
  predict t c := t.predict c.1 c.2
  scenarios := (``Scenario.Holds, ``existsUnique_holds)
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
  results :=
    [("With a declarative complement, Theiler, Roelofsen and Aloni's theory has Gajewski's outcomes in every model.",
        ``NegatedAttitudes.TheilerEtAl2019.notThinkOutcome_eq_gajewski),
      ("One negation above two neg-raising predicates reaches the lower complement through *believe* over *want* on Gajewski's and Romoli's theories, and through *want* over *believe* only on Romoli's.",
        ``lowers_iff)]
  missing :=
    ["Neg-raising predicates in the restrictor of a universal, where Romoli derives an inference that the presuppositional theories do not.",
      "Complements that are questions, where Theiler, Roelofsen and Aloni part from Gajewski."]

end NegRaising

/-! ### Free choice -/

section Permission

open FreeChoice FreeChoice.Theory

/-- The scenarios, named. -/
def permissionScenarios : List (Scenario × String) :=
  [(.neither, "neither allowed"), (.justOne, "just one allowed"),
    (.each, "each, not both together"), (.together, "both together allowed")]

/-- *You may have cake or ice cream*, and its negation. -/
def freeChoice : Exhibit Theory (Sentence × Scenario) where
  id := "free-choice"
  title := "Free choice"
  file := "Comparisons/FreeChoice.lean"
  issue := "Whether free choice is an implicature, a presupposition or part of the semantics. The prohibition is where they part: is it false of someone allowed just one option, or neither true nor false?"
  theories :=
    [{ theory := fox
       name := "Fox"
       key := "fox-2007"
       source := "recursive exhaustification by innocent exclusion"
       conditions :=
         [("literally", "cake or ice cream is allowed"),
          ("true iff", "each is allowed, and not both together"),
          ("false iff", "neither is allowed, by the literal meaning"),
          ("negation", "has nothing to strengthen, so the prohibition is false once either is allowed")]
       definitions := [``Fox2007.sauerlandAlt,
         ``FreeChoice.Fox2007.mayOutcome,
         ``FreeChoice.Fox2007.mayNotOutcome]
       proof := ``FreeChoice.Fox2007.mayOutcome_eq },
      { theory := barLevFox
        name := "Bar-Lev & Fox"
        key := "bar-lev-fox-2020"
        source := "one exhaustification, by innocent exclusion and innocent inclusion"
        conditions :=
          [("literally", "cake or ice cream is allowed"),
           ("true iff", "each is allowed, and not both together"),
           ("false iff", "neither is allowed, by the literal meaning"),
           ("negation", "has nothing to strengthen, so the prohibition is false once either is allowed")]
        definitions := [``BarLevFox2020.fcAlts,
          ``FreeChoice.BarLevFox2020.mayOutcome,
          ``FreeChoice.BarLevFox2020.mayNotOutcome]
        proof := ``FreeChoice.BarLevFox2020.mayOutcome_eq },
      { theory := delPinalEtAl
        name := "Del Pinal, Bassi & Sauerland"
        key := "delpinal-bassi-sauerland-2024"
        source := "presuppositional exhaustification, with the presupposition that the options are alike"
        conditions :=
          [("defined iff", "each is allowed or neither is"),
           ("true iff", "each is allowed"),
           ("negation", "leaves the presupposition in place")]
        definitions := [``DelPinalBassiSauerland2024.pexPossOr,
          ``FreeChoice.DelPinalBassiSauerland2024.mayOutcome,
          ``FreeChoice.DelPinalBassiSauerland2024.mayNotOutcome]
        proof := ``FreeChoice.DelPinalBassiSauerland2024.mayOutcome_eq },
      { theory := aloni
        name := "Aloni"
        key := "aloni-2022"
        source := "bilateral state-based semantics with neglect of the empty state"
        conditions :=
          [("true iff", "each is allowed"),
           ("false iff", "neither is allowed"),
           ("negation", "swaps the two")]
        definitions := [``Aloni2022.possAOrB,
          ``FreeChoice.Aloni2022.mayOutcome,
          ``FreeChoice.Aloni2022.mayNotOutcome]
        proof := ``FreeChoice.Aloni2022.mayOutcome_eq }]
  sentences :=
    [("You may have cake or ice cream.", "",
        permissionScenarios.map fun (s, n) ↦ ((.may, s), n)),
      ("You may not have cake or ice cream.", "",
        permissionScenarios.map fun (s, n) ↦ ((.mayNot, s), n))]
  predict t c := t.predict c.1 c.2
  scenarios := (``Scenario.Holds, ``existsUnique_holds)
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
  results :=
    [("Fox's theory and Bar-Lev and Fox's have the same outcomes for both sentences in every scenario.",
        ``not_separates_fox_barLevFox),
      ("If *you may have cake and ice cream* is a relevant alternative, Del Pinal, Bassi and Sauerland's sentence is not true either where both together are allowed.",
        ``not_true_of_relevant)]
  missing :=
    ["Wide-scope disjunction, *you may have cake or you may have ice cream*.",
      "Free choice under quantifiers and under negative factives.",
      "Geurts's account, which says what the speaker believes and gives the sentence no value at a world."]

end Permission

/-! ### Knowing who -/

section Questions

open KnowingWho KnowingWho.Theory George2011.Examples

/-- *Bill knows who called*. -/
def knowingWho : Exhibit Theory Scenario where
  id := "knowing-who"
  title := "Knowing who"
  file := "Comparisons/KnowingWho.lean"
  issue := "How exhaustive knowledge has to be for *Bill knows who called*: of some caller, of every caller, or of everyone whether they called."
  theories :=
    [{ theory := mentionSome
       name := "Mention-some"
       key := "belnap-1982"
       source := "knowing some true answer, also allowed by Groenendijk and Stokhof beside their own reading"
       conditions :=
         [("true iff", "he knows of some caller that they called")]
       definitions := [``Question.KnowsSomeAnswer]
       proof := ``knows_mentionSome_iff },
      { theory := karttunen
        name := "Karttunen"
        key := "karttunen-1977"
        source := "weakly exhaustive: knowing every true answer"
        conditions :=
          [("true iff", "he knows of every caller that they called and, if nobody did, knows that")]
        definitions := [``Karttunen1977.wh,
          ``Karttunen1977.Knows]
        proof := ``knows_karttunen_iff_of_exists },
      { theory := gs
        name := "Groenendijk & Stokhof"
        key := "groenendijk-stokhof-1984"
        source := "strongly exhaustive: knowing the cell of the partition"
        conditions :=
          [("true iff", "he knows of everyone whether they called")]
        definitions := [``GroenendijkStokhof1984.who,
          ``GroenendijkStokhof1984.Knows]
        proof := ``knows_gs_iff }]
  sentences :=
    [("Bill knows who called.", "",
      [(.everyone, "knows of everyone whether they called"),
        (.callers, "knows all the callers, not that they are all"),
        (.someCallers, "knows some callers, not all"), (.noCaller, "knows no caller"),
        (.nobodyKnown, "nobody called, and he knows it"),
        (.nobodyUnknown, "nobody called, and he doesn't know it")])]
  predict := Theory.predict
  scenarios := (``Scenario.Holds, ``existsUnique_holds)
  derivation := ``outcome_eq_predict
  assumed := ["The people who might have called are the same in every world.",
    "The scenarios do not record false beliefs."]
  additions := []
  derived := []
  evidence :=
    [{ name := "Knowing who and not who not"
       sentence := ex17.primaryText
       source := ("george-2011", ex17.source.paperLabel)
       report := "True of Rupert, who has the complete list of those admitted and not of those rejected."
       bearing := "Fits where a sentence of this form can be true. George says that speakers differ, and that *weren't admitted* can be taken as *were rejected*, which would remove the contradiction."
       cases := []
       proof := ``rupert
       fit t _ := if t = gs then .clashes else .fits },
      { name := "Janna, no false belief"
        sentence := ex33.primaryText
        source := ("george-2011", ex33.source.paperLabel)
        report := "True. Janna knows the one place that sells papers and has no opinion on the other."
        bearing := "Fits where the sentence is true of someone who knows every true answer and not that there are no more."
        cases := [.callers]
        proof := ``janna_red
        fit := Exhibit.fitWhere Theory.predict [(.callers, fun o ↦ o = .true)] },
      { name := "Red, a false belief"
        sentence := ex34.primaryText
        source := ("george-2011", ex34.source.paperLabel)
        report := "Not true. Red knows what Janna knows, and wrongly believes that the other place sells papers too."
        bearing := "Red is in the same scenario as Janna, so no theory here fits both. What separates them is a false belief, which none of the three theories mentions."
        cases := [.callers]
        proof := ``janna_red
        fit := Exhibit.fitWhere Theory.predict [(.callers, fun o ↦ o ≠ .true)] }]
  results :=
    [("Karttunen's theory and Groenendijk and Stokhof's part only where Bill knows all the callers but not that they are all.",
        ``separates_gs_iff),
      ("The mention-some reading parts from Karttunen's theory where Bill knows only some of the callers, and where he knows that nobody called.",
        ``separates_mentionSome_iff),
      ("On Groenendijk and Stokhof's theory nobody knows who called without knowing who didn't.",
        ``not_knows_and_not_knows_compl)]
  missing :=
    ["Intermediate exhaustivity, which adds to Karttunen's theory that Bill has no false belief about who called.",
      "Predicates other than *know*."]

end Questions

/-! ### The page -/

/-- Everything that the page shows. -/
def json : Json :=
  .mkObj [("outcomes", Lean.toJson (outcomes.map Outcome.describe)),
    ("exhibits", .arr #[bathroom.toJson, plural.toJson, definite.toJson,
      projection.toJson, negRaising.toJson, freeChoice.toJson, knowingWho.toJson])]

/-! ### Agreement with the comparisons

The evidence is entered above as conditions on outcomes. These check it against the theorems that it
cites, for the theories without additions. The ratings are left out, as their fit is computed by the
search of `Linglib/Semantics/Outcome/Interaction.lean` and not entered here. -/

section Agreement

theorem bathroom_evidence : ((bathroom.evidence.drop 1).map fun e ↦
    (bathroom.theories.map (·.theory)).filter fun t ↦ e.fit t [] = .fits) =
      [[.hofmann, .elliott, .elliottExh, .chatain], [.hofmann],
        [.elliott, .elliottExh, .abneyKeshet, .chatain]] := by
  decide

theorem plural_evidence : (plural.evidence.map fun e ↦
    (plural.theories.map (·.theory)).filter fun t ↦ e.fit t [] = .fits) =
      [[.kriz, .krizSpector, .magri, .barLev, .guerriniWehbe],
        [.kriz, .krizSpector, .guerriniWehbe], [.magri, .barLev]] := by
  decide

theorem freeChoice_evidence : ∀ e ∈ freeChoice.evidence, ∀ t, e.fit t [] = .fits := by
  decide

theorem definite_evidence : ∀ e ∈ definite.evidence, ∀ t,
    e.fit t [] = .fits ↔ t ≠ .strawson := by
  decide

theorem projection_evidence : ∀ t, (projection.evidence.map fun e ↦ e.fit t [] = .fits) =
    [t.Fits .sonAnd, t.Fits .andSon, t.Fits .noSonOr, t.Fits .orNoSon] := by
  intro t
  cases t <;> simp only [projection, List.map, List.cons.injEq, eq_iff_iff, and_true] <;> decide

open George2011.Examples in
theorem knowingWho_evidence : ∀ t, ((knowingWho.evidence.drop 1).map fun e ↦
    decide (e.fit t [] = .fits)) =
      [decide (KnowingWho.FitsCallers t ex33), decide (KnowingWho.FitsCallers t ex34)] := by
  decide

end Agreement

end Explorer
