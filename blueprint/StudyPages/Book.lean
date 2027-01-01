module

public import VersoManual
public import VersoBlueprint
public import VersoBlueprint.Commands.Graph
public import StudyPages.Areas.DynamicMeaning
public import StudyPages.Areas.Modality
public import StudyPages.Areas.Plurality
public import StudyPages.Areas.Quantification
public import StudyPages.Topics.FreeChoice
public import StudyPages.Topics.PluralDefinites
public import StudyPages.Topics.NegRaising
public import StudyPages.Topics.BathroomDisjunctions
public import StudyPages.Topics.Definites
public import StudyPages.Topics.Projection
public import StudyPages.Topics.KnowingWho
public import StudyPages.KratzerShimoyama2002

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Linglib study pages" =>
%%%
shortTitle := "Study pages"
%%%

Formal semantics in ordinary notation, with the Lean statement behind each definition and result. An area page gives the definitions shared by the theories of a field and the points on which they differ. A topic page sets the theories of one phenomenon side by side. A paper page follows one paper.

# Areas
%%%
file := "Areas"
number := false
%%%

:::table +header
* * Area
  * Shared definitions
  * Points of variation
* * {ref "area-quantification"}[Quantification and scope]
  * Determiners as relations between sets; conservativity, monotonicity; one quantifier in the scope of another
  * Movement, continuations or type shifting; scope islands; decomposition of _most_
* * {ref "area-plurality"}[Plurality and part-whole structure]
  * Parts, sums and atoms; plural closure; cumulative and quantised reference
  * Distributivity; groups; reciprocals; plural number; homogeneity
* * {ref "area-modality"}[Modality and conditionals]
  * Accessibility; modal base and ordering source; worlds selected by an antecedent
  * Uniqueness of the closest world; antecedent strengthening; disjunctive antecedents; epistemic modals; position of the modal; likelihood
* * {ref "area-dynamic"}[Dynamic meaning]
  * Information states; updates and context change potentials; random assignment; presupposition and validity
  * Negation; weak and strong donkey sentences; plural information states; epistemic modals
:::

{include 2 StudyPages.Areas.Quantification}

{include 2 StudyPages.Areas.Plurality}

{include 2 StudyPages.Areas.Modality}

{include 2 StudyPages.Areas.DynamicMeaning}

# Topics
%%%
file := "Topics"
number := false
%%%

Each page states the truth conditions that the theories give, tabulates their predictions, and says which sentences and scenarios tell them apart.

:::table +header
* * Topic
  * Point at issue
  * Theories
* * {ref "topic-free-choice"}[Free choice]
  * Free choice as implicature, presupposition, or semantics
  * Fox; Bar-Lev and Fox; Del Pinal, Bassi and Sauerland; Aloni
* * {ref "topic-plurals"}[Plural definites and homogeneity]
  * Source of the truth-value gap in _the kids laughed_
  * Križ; Križ and Spector; Magri; Bar-Lev; Guerrini and Wehbe
* * {ref "topic-neg-raising"}[Neg-raising]
  * The excluded middle as presupposition or as alternative
  * Gajewski; Theiler, Roelofsen and Aloni; Romoli
* * {ref "topic-bathroom"}[Bathroom disjunctions]
  * Existential, universal, and uniqueness readings of the pronoun
  * Hofmann; Elliott; Abney and Keshet; Chatain
* * {ref "topic-definites"}[Definite descriptions]
  * Uniqueness as assertion or as presupposition
  * Russell; Strawson
* * {ref "topic-projection"}[Presupposition projection]
  * Effect of the order of the parts
  * Bochvar; Peters; Kleene
* * {ref "topic-knowing-who"}[Embedded questions]
  * Degree of exhaustivity
  * Mention-some; Karttunen; Groenendijk and Stokhof
:::

{include 2 StudyPages.Topics.FreeChoice}

{include 2 StudyPages.Topics.PluralDefinites}

{include 2 StudyPages.Topics.NegRaising}

{include 2 StudyPages.Topics.BathroomDisjunctions}

{include 2 StudyPages.Topics.Definites}

{include 2 StudyPages.Topics.Projection}

{include 2 StudyPages.Topics.KnowingWho}

# Papers
%%%
file := "Papers"
number := false
%%%

:::table +header
* * Paper
  * Subject
* * {ref "kratzer-shimoyama-2002"}[Kratzer and Shimoyama 2002]
  * Indeterminate pronouns, and free choice _irgendein_ as an implicature
:::

{include 2 StudyPages.KratzerShimoyama2002}

{blueprint_graph}
