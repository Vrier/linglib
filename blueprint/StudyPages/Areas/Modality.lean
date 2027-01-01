module

public import VersoManual
public import VersoBlueprint
public import Comparisons.Counterfactuals
public import Linglib.Logic.Modal.Basic
public import Linglib.Semantics.Conditionals.Closest
public import Linglib.Semantics.Conditionals.Horizon
public import Linglib.Semantics.Conditionals.Restrictor
public import Linglib.Semantics.Conditionals.SelectionFunction
public import Linglib.Semantics.Conditionals.VariablyStrict
public import Linglib.Semantics.Modality.ConversationalBackground.Necessity
public import Linglib.Semantics.Modality.DomainSemantics
public import Studies.Hacquard2010
public import Studies.Kratzer1977
public import Studies.Kratzer1981
public import Studies.Kratzer2012
public import Studies.Lassiter2015
public import Studies.Lewis1973b
public import Studies.McKayVanInwagen1977
public import Studies.Santorio2018
public import Studies.Stalnaker1968
public import StudyPages.Comparison
public import StudyPages.Example
public import StudyPages.Macros
public import StudyPages.Source
public meta import StudyPages.Example
public meta import StudyPages.Source

open Verso.Genre
open Verso.Genre.Manual
open Informal
open StudyPages

set_option verso.blueprint.autoDeps true
set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Modality and conditionals" =>
%%%
tag := "area-modality"
file := "Modality"
htmlSplit := .never
%%%

Definitions shared by theories of modals such as _must_ and _can_ and of conditionals such as _if it rains, the match will be cancelled_, the main results about them, and the points on which the theories differ. A modal quantifies over a set of possible worlds, and a conditional over worlds in which its antecedent is true.

The accounts of conditionals below differ on the worlds that the antecedent selects ({bpref "mo_relations"}[]), on uniqueness of the closest world ({bpref "mo_uniqueness"}[]), on the failure of antecedent strengthening ({bpref "mo_horizon"}[]), and on disjunctive antecedents ({bpref "mo_truthmakers"}[]). The accounts of modals differ on the information that epistemic modals depend on ({bpref "mo_domain_validity"}[]), on the position of the modal ({bpref "mo_actuality"}[]), and on comparisons of likelihood ({bpref "mo_likelihood"}[]).

The definitions are Linglib's, and the theories are its formalisations of the papers, made without the papers' authors. The panel under each definition or result contains the corresponding Lean. Lean has checked the proof of every result. The match between the Lean and the wording and formulas on this page is unchecked, as is the match between the page and the papers.

# Accessibility

$`W` is the set of worlds. A proposition is a set of worlds, and $`p, q` are propositions.

:::definition "mo_box" (lean := "ModalLogic.Box, ModalLogic.Diamond")
Let $`R` be a relation to worlds, the *accessibility* relation.

$$`\begin{aligned}
\Box_R\, p \text{ is true at } w &\iff p \text{ is true at every } v \text{ with } w \mathrel{R} v \\
\Diamond_R\, p \text{ is true at } w &\iff p \text{ is true at some } v \text{ with } w \mathrel{R} v
\end{aligned}`
:::

{definitions Linglib.Logic.Modal.Defs "Box, Diamond"}

:::theorem "mo_dual" (lean := "ModalLogic.compl_box_compl, ModalLogic.box_mono, ModalLogic.box_inf, ModalLogic.diamond_sup")
*Duality and monotonicity.* $`\Diamond_R\, p` is $`\neg\Box_R\neg p`. Both operators are upward monotone. $`\Box_R` distributes over conjunction and $`\Diamond_R` over disjunction.
:::

# Conversational backgrounds

:::definition "mo_background" (lean := "ConversationalBackground, ConversationalBackground.accessibleWorlds, ConversationalBackground.IsRealistic")
A *conversational background* $`f` assigns a set of propositions, the premises, to each world, or to each event or other object to which a modal is anchored. The worlds accessible from $`w` are those in which all premises are true, $`\bigcap f(w)`.

$`f` is *realistic* if $`w` is among the worlds accessible from $`w`.
:::

{definitions Linglib.Semantics.Modality.ConversationalBackground.Basic "ConversationalBackground, accessibleWorlds, IsRealistic"}

Phrases such as _in view of what the law provides_ name a background.

:::theorem "mo_simple" (lean := "ConversationalBackground.simpleNecessity, ConversationalBackground.box_accessible_iff, ConversationalBackground.isRealistic_id_iff, ConversationalBackground.isRealistic_iff_pure_le_simpleNecessity")
*Simple necessity.* $`p` is a *simple necessity* at $`w` if it follows from the premises, $`\bigcap f(w) \subseteq p`. This is $`\Box_R` for the accessibility relation given by $`f`. The background is realistic if and only if this relation is reflexive, and if and only if every simple necessity at $`w` is true at $`w`, for every $`w`.
:::

:::definition "mo_ordering" (lean := "ConversationalBackground.bestWorlds, ConversationalBackground.LimitAssumption")
Kratzer's modals have two backgrounds. The *modal base* $`f` gives the accessible worlds, and the *ordering source* $`g` ranks them.

$$`u \leq_{g(w)} v \iff \text{every premise in } g(w) \text{ that is true at } v \text{ is true at } u`

The *best* worlds are the accessible worlds than which no accessible world is strictly better. The *Limit Assumption* says that every accessible world has a best world at least as good as it.
:::

{definitions Linglib.Semantics.Modality.ConversationalBackground.Basic "ConversationalBackground.bestWorlds"}
{definitions Linglib.Semantics.Modality.ConversationalBackground.Necessity "ConversationalBackground.LimitAssumption"}

:::definition "mo_necessity" (lean := "ConversationalBackground.mem_necessity, ConversationalBackground.possibility, ConversationalBackground.weakNecessity")
$`p` is a *necessity* at $`w` if every accessible world $`u` has an accessible world $`v` at least as good such that $`p` is true at every accessible world at least as good as $`v`.

$`p` is a *possibility* if $`\neg p` is not a necessity.

$`p` is a *weak necessity* if $`p` is a better possibility than $`\neg p`. Here $`p` is at least as good a possibility as $`q` if every accessible $`q`-world has an accessible $`p`-world at least as good.
:::

:::theorem "mo_limit" (lean := "ConversationalBackground.necessity_eq_principal, ConversationalBackground.necessity_eq_principal_of_finite, Kratzer2012.not_limitAssumption_atLeast, Kratzer2012.necessity_atLeast")
*Necessity as truth in the best worlds.* Under the Limit Assumption, and so if there are finitely many worlds, $`p` is a necessity if and only if it is true in all the best worlds.

The assumption can fail. With a world for each number and the premises _at least n_ for every $`n`, there are no best worlds, and the necessities are the propositions true from some number on.
:::

:::theorem "mo_consistency" (lean := "ConversationalBackground.necessity_neBot_iff, ConversationalBackground.weakNecessity_of_mem_necessity, ConversationalBackground.goodPossibility_of_weakNecessity, ConversationalBackground.possibility_of_goodPossibility")
*Entailments between modal forces.* The necessities at $`w` are consistent if and only if some world is accessible. In that case necessity entails weak necessity, and weak necessity entails possibility.
:::

:::theorem "mo_one_background" (lean := "Kratzer1977.mustInView_iff_mem_necessity, Kratzer1977.mustInView_iff_of_consistent, Kratzer1981.facts_have_priority")
*One background and two.* Kratzer 1977 has a single background and quantifies over the consistent subsets of its premises. This is necessity with an empty modal base and the premises as ordering source. For consistent premises it is simple necessity.

Separating the two backgrounds changes the predictions. Someone wants to become mayor and wants not to go to the pub, and can become mayor only by going to the pub. Pooling facts and wishes makes it possible to become mayor without the pub. With the facts in the modal base and the wishes in the ordering source this is not possible.
:::

# Conditionals

:::definition "mo_selection" (lean := "Conditional.selectionImp, Conditional.materialImp, Conditional.strictImp, Conditional.closestImp, Conditional.orderingImp")
_If p, q_ is true at $`w` if $`q` is true at every world selected for $`p` at $`w`. The accounts differ in the selected worlds.

* *Material conditional*: $`w` itself, if $`p` is true there.
* *Strict conditional*: the accessible $`p`-worlds.
* *Closest worlds*: the $`p`-worlds to which no $`p`-world is strictly closer, for an ordering of worlds by their similarity to $`w`.
* *Best worlds*: the accessible $`p`-worlds than which none is strictly better, for an ordering of worlds at $`w`.
:::

{definitions Linglib.Semantics.Conditionals.Basic "selectionImp, materialImp, strictImp, closestImp, orderingImp"}

:::definition "mo_variably_strict" (lean := "Conditional.mem_variablyStrictImp, Conditional.mem_variablyStrictImp_iff_exists, Conditional.might")
Lewis's *variably strict* conditional does not refer to closest worlds. For a total ordering, _if p, would q_ is true at $`w` if there is no accessible $`p`-world, or if there is an accessible $`p`-world $`v` such that $`q` is true at every accessible $`p`-world at least as close as $`v`.

_If p, might q_ is the negation of _if p, would not q_.
:::

{definitions Linglib.Semantics.Conditionals.VariablyStrict "variablyStrictImp, LimitAssumption, StalnakerAssumption"}

:::definition "mo_selection_function" (lean := "Conditional.SelectionFunction, Conditional.mem_selectionImp_selection")
Stalnaker's *selection function* picks one world $`s(w, p)` for each world and each possible proposition. $`p` is true at $`s(w, p)`, and $`s(w, p) = w` if $`p` is true at $`w`. _If p, q_ is true at $`w` if $`q` is true at $`s(w, p)`, or if $`p` is impossible.
:::

:::theorem "mo_relations" (lean := "Conditional.strictImp_eq_orderingImp, Conditional.closestImp_eq_orderingImp, Conditional.forall_mem_variablyStrictImp_iff_mem_orderingImp, Conditional.variablyStrictImp_subset_orderingImp")
*Relations between the accounts.* The strict conditional is the conditional of the best worlds for an ordering on which all worlds are equally good. The conditional of the closest worlds is the case in which all worlds are accessible.

The variably strict conditional entails the conditional of the best worlds. For a given $`p` the two agree on every $`q` if and only if every accessible $`p`-world has a closest accessible $`p`-world at least as close.
:::

:::theorem "mo_restrictor" (lean := "Conditional.Restrictor.variablyStrictImp_eq_setOf_mem_necessity, Conditional.Restrictor.might_variablyStrictImp_eq_setOf_possibility, Conditional.Restrictor.orderingImp_eq_setOf_bestWorlds_subset, Conditional.Restrictor.strictImp_eq_setOf_mem_simpleNecessity")
*Antecedents as restrictors.* For Kratzer, following Lewis, an _if_-clause adds a premise to the modal base of a modal. _If p, must q_ says that $`q` is a necessity for the modal base with $`p` added. This is the variably strict conditional for the ordering given by the ordering source. With an empty ordering source it is the strict conditional. _If p, might q_ is Lewis's _might_ conditional.
:::

::::theorem "mo_inferences" (lean := "Counterfactuals.follows_iff")
*Inferences and assumptions about similarity.* The conditional is Lewis's, all worlds are accessible, and similarity is a total ordering at every world. An inference is valid under the assumptions in the second column, and has a counterexample without them.

:::table +header
* * Inference
  * Assumptions
* * From _if A, B_ and _if A, C_ to _if A, B and C_
  * none
* * From _if A, C_ and _if B, C_ to _if A or B, C_
  * none
* * From _if A, B_ and _if A, C_ to _if A and B, C_
  * none
* * From _if A, C_ and _if A, might B_ to _if A and B, C_
  * none
* * From _if A, C_ and _A_ to _C_
  * weak centring
* * From _A_ and _C_ to _if A, C_
  * centring, or weak centring and uniqueness
* * From _if A, B_ for every _B_ in an infinite set to _if A, C_, where the set entails _C_
  * limit
* * _If A, C_ or _if A, not C_
  * uniqueness
* * From _if A, might C_ to _if A, C_, for possible _A_
  * uniqueness
* * Antecedent strengthening: from _if A, C_ to _if A and B, C_
  * not valid under any of the four
* * Transitivity and contraposition
  * not valid under any of the four
:::

*Weak centring*: no world is closer to $`w` than $`w`. *Centring*: every other world is less close. *Limit*: every $`p`-world has a closest $`p`-world at least as close. *Uniqueness*: every possible proposition has exactly one closest world. Centring includes weak centring, and uniqueness includes the limit assumption.
::::

# Points of variation

## Uniqueness of the closest world

:::theorem "mo_uniqueness" (lean := "Conditional.stalnakerAssumption_iff_limitAssumption, Conditional.stalnakerAssumption_iff_forall_mem_or_compl, Conditional.StalnakerAssumption.mem_might_iff, Stalnaker1968.isSelectionFunction_minimals")
*Conditional excluded middle.* _If p, q_ or _if p, not q_ is true for all $`p` and $`q` if and only if every possible antecedent has exactly one closest world, as Stalnaker assumes and Lewis does not. Uniqueness amounts to the Limit Assumption together with the absence of ties.

Under uniqueness _if p, might q_ and _if p, would q_ are equivalent for possible $`p`, if _might_ is defined as in {uses "mo_variably_strict"}[]. An ordering that is total, centred and satisfies uniqueness gives a selection function in Stalnaker's sense.
:::

## Antecedent strengthening

A Sobel sequence has the form _if A, C; but if A and B, not C_.

:::theorem "mo_sobel" (lean := "Conditional.strictImp_anti_left, Lewis1973b.sobel")
*Sobel sequences.* The strict conditional validates antecedent strengthening, so both parts of a Sobel sequence can be true only if no accessible world is an A-and-B-world. The variably strict conditional can make every stage of a sequence of any length true, with possible antecedents.
:::

:::theorem "mo_horizon" (lean := "Conditional.horizonCounterfactual, Conditional.not_antitone_posExt_horizonCounterfactual, Conditional.strawsonAntiAdditive_horizonCounterfactual")
*Modal horizons.* For von Fintel a counterfactual is a strict conditional over a set of worlds supplied by the context, the *modal horizon*. It presupposes that the horizon contains a $`p`-world, and the horizon is expanded when it does not.

For a fixed horizon that contains a $`q`-world, antecedent strengthening is not valid in the classical sense, since the stronger antecedent may be true nowhere in the horizon. It is valid in Strawson's sense: if the premise is true and the presupposition of the conclusion holds, the conclusion is true.
:::

Strawson validity leads to an account of _any_ in antecedents, where negative polarity items are acceptable. From von Fintel 1999:

{examples VonFintel1999 "ex70a"}

## Disjunctive antecedents

From Alonso-Ovalle 2009:

{examples AlonsoOvalle2009 "1"}

:::theorem "mo_simplification" (lean := "McKayVanInwagen1977.bumperCrop_lewis_true, McKayVanInwagen1977.bumperCrop_conjunction_false, McKayVanInwagen1977.sda_invalid")
*Simplification of disjunctive antecedents.* The inference from _if A or B, C_ to _if B, C_ is not valid for Lewis's conditional. In a model where good weather is closer than the sun's growing cold, Lewis's conditional makes (1) true, while the conjunction of _if we had had good weather, …_ and _if the sun had grown cold, …_ is false.

Simplification also has apparent counterexamples. McKay and van Inwagen discuss _if Spain had fought on the Axis side or the Allied side, it would have fought on the Axis side_, which Lewis's conditional can make true.
:::

:::theorem "mo_truthmakers" (lean := "Santorio2018.truthmakers_disjunction, Santorio2018.distributiveImp_truthmakers_disjunction, Santorio2018.disjunctiveImp_truthmakers, Santorio2018.spain_collective, Santorio2018.spain_not_distributive")
*Antecedents with several propositions.* In Santorio's theory an antecedent contributes a set of propositions, its truthmakers. Those of a disjunction are its disjuncts, provided that neither entails the other.

* With a distributivity operator the conditional is the conjunction of _if A, C_ and _if B, C_, each with the closest worlds.
* Without the operator, and with finitely many alternatives, it is the conditional of the closest worlds for the disjunction as a whole. This version is true of the sentence about Spain, and the distributive one is not.
:::

## Epistemic modals and information

From Yalcin 2007:

{examples Yalcin2007 "4, 9"}

:::definition "mo_domain" (lean := "DomainSemantics.Sentence, DomainSemantics.Sentence.might, DomainSemantics.Sentence.must, DomainSemantics.Sentence.AcceptedIn, DomainSemantics.InformationalConsequence")
In *domain semantics* truth is relative to an information state $`s`, a set of worlds, and a world $`w`. _Might_ $`\varphi` is true if $`\varphi` is true at some world in $`s`, and _must_ $`\varphi` if it is true at every world in $`s`.

$`s` *accepts* $`\varphi` if $`\varphi` is true relative to $`s` at every world in $`s`. *Informational consequence* is preservation of acceptance.
:::

{definitions Linglib.Semantics.Modality.DomainSemantics "might, must, AcceptedIn, InformationalConsequence"}

:::theorem "mo_domain_validity" (lean := "DomainSemantics.informationalConsequence_compl_inf_might, DomainSemantics.informationalConsequence_might_iff, DomainSemantics.Sentence.acceptedIn_must_iff, DomainSemantics.diagonalConsequence_compl_inf_might_iff")
*Epistemic contradictions.* Only the empty state accepts _not p and might p_. For $`p` true in some worlds and false in others, _might p_ does not entail _p_. A state accepts _must_ $`\varphi` if and only if it accepts $`\varphi`.

If consequence is preservation of truth at a state and a world in it, _not p and might p_ is consistent for the same $`p`.
:::

On a theory with accessibility from a world, _not p and might p_ is true at a $`\neg p`-world from which a $`p`-world is accessible. For the dynamic formulation see {ref "area-dynamic"}[Dynamic meaning].

## Position of the modal

From Hacquard 2006 and 2010:

{examples Hacquard2006 "ex22a, ex23a"}

{examples Hacquard2010 "ex18_19" (readings := true)}

:::theorem "mo_actuality" (lean := "Hacquard2010.Sentence, Hacquard2010.happens_of_low, Hacquard2010.Model.not_happens")
*Actuality entailments.* In Hacquard's theory the accessible worlds are given by an event. A modal above aspect depends on the speech event or an attitude event, and a modal below aspect on the event of the verb phrase.

With perfective aspect above a possibility modal, the sentence entails that the event described took place, if an event of the kind described in one world is of that kind in every world where it occurs. A modal above the perfective, and a modal below the imperfective, have no such entailment.
:::

## Comparison of likelihood

From Lassiter 2015:

{examples Lassiter2015 "ex4, ex2b"}

:::theorem "mo_likelihood" (lean := "Lassiter2015.disjunction_puzzle, Lassiter2015.modifiedDisjunctionPuzzle_of_rightUnion, Lassiter2015.lottery_collapse, Lassiter2015.lottery_four, Lassiter2015.lottery_not_fourteen")
*Orderings and probabilities.* Suppose that $`p` is at least as likely as $`q` if every $`q`-world has a $`p`-world at least as highly ranked. In a finite lottery, if Sam is then at least as likely to win as each other person, he is at least as likely to win as not.

A probability measure does not have this consequence. In a fair lottery with a million tickets, two for each person, the premise is true and the conclusion false.
:::

# Related topics not covered

* Attitude verbs, whose lexical entries Linglib has under attitudes.
* Conditionals with interventions on causal models.
* Counterfactuals without possible worlds, as in Fine's truthmaker semantics.
* Tense and aspect in conditionals, and the difference between indicative and subjunctive.
* Free choice readings of _may_ with disjunction. See {ref "topic-free-choice"}[Free choice].
* Weak necessity modals such as _ought_, beyond the definition above.
* Triviality results for the probability of conditionals.

# References

{references "alonso-ovalle-2009, hacquard-2006, hacquard-2010, kratzer-1977, kratzer-1981, kratzer-1986, kratzer-1991, kratzer-2012, lassiter-2015, lewis-1973b, lewis-1975, lewis-1981, mckay-vaninwagen-1977, santorio-2018, stalnaker-1968, stalnaker-1981, veltman-1996, von-fintel-1999, von-fintel-2001, yalcin-2007"}
