module

public import VersoManual
public import VersoBlueprint
public import VersoBlueprint.Commands.Graph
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

Formal semantics in ordinary notation, with the Lean statement behind each definition and result. An area page collects the definitions that the theories of a field share, and says where they part. A topic page sets the theories of one phenomenon side by side. A paper page follows one paper.

# Areas
%%%
file := "Areas"
number := false
%%%

:::table +header
* * Area
  * What is shared
  * Where theories choose
* * {ref "area-quantification"}[Quantification and scope]
  * Determiners as relations between sets; conservativity, monotonicity; one quantifier in the scope of another
  * Movement, continuations or type shifting; what is a scope island; whether _most_ is a superlative
:::

{include 2 StudyPages.Areas.Quantification}

# Topics
%%%
file := "Topics"
number := false
%%%

Each page states the truth conditions that the theories give, tabulates their predictions, and says which sentences and scenarios tell them apart.

:::table +header
* * Topic
  * The question
  * Theories
* * {ref "topic-free-choice"}[Free choice]
  * Implicature, presupposition, or semantics?
  * Fox; Bar-Lev and Fox; Del Pinal, Bassi and Sauerland; Aloni
* * {ref "topic-plurals"}[Plural definites and homogeneity]
  * Where does the gap of _the kids laughed_ come from?
  * Križ; Križ and Spector; Magri; Bar-Lev; Guerrini and Wehbe
* * {ref "topic-neg-raising"}[Neg-raising]
  * Is the excluded middle presupposed or an alternative?
  * Gajewski; Theiler, Roelofsen and Aloni; Romoli
* * {ref "topic-bathroom"}[Bathroom disjunctions]
  * Some bathroom, every bathroom, or the only one?
  * Hofmann; Elliott; Abney and Keshet; Chatain
* * {ref "topic-definites"}[Definite descriptions]
  * Is there being one king asserted or presupposed?
  * Russell; Strawson
* * {ref "topic-projection"}[Presupposition projection]
  * Does the order of the parts matter?
  * Bochvar; Peters; Kleene
* * {ref "topic-knowing-who"}[Knowing who]
  * How exhaustive is the knowledge?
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
  * What the page covers
* * {ref "kratzer-shimoyama-2002"}[Kratzer and Shimoyama 2002]
  * Indeterminate pronouns, and free choice _irgendein_ as an implicature
:::

{include 2 StudyPages.KratzerShimoyama2002}

{blueprint_graph}
