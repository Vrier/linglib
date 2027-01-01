module

public import VersoManual
public import VersoBlueprint
public import Comparisons.Explorer
public import StudyPages.Comparison
public import StudyPages.Macros

open Verso.Genre
open Verso.Genre.Manual
open Informal
open StudyPages

set_option verso.blueprint.autoDeps true
set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Bathroom disjunctions" =>
%%%
tag := "topic-bathroom"
file := "BathroomDisjunctions"
htmlSplit := .never
%%%

_Either there isn't a bathroom, or it is upstairs._ The pronoun has no antecedent that classical dynamic semantics makes available, since the indefinite is under negation and in the other disjunct.

*Point at issue.* The theories differ on the truth conditions with several bathrooms: one of them has to be upstairs, or all of them, or the sentence presupposes that there is only one. The theories agree if there is at most one bathroom ({bpref "bd_agree"}[]). They come apart if some bathrooms are upstairs and others are not ({bpref "bd_mixed"}[]).

*Status.* The theories are Linglib's formalizations of the papers and were not written by the papers' authors. Each definition and result is stated in ordinary notation, and the panel under it holds the Lean it stands for. Lean has checked the proof of every result, but not that the wording and formulas here say the same as the Lean. The truth conditions were checked against the four papers.

# Scenarios

:::definition "bd_scenarios" (lean := "BathroomDisjunction.Scenario.Holds, BathroomDisjunction.existsUnique_holds")
Let $`B` be the property of being a bathroom and $`U` that of being upstairs. The scenarios are sorted by whether there is no bathroom, one or several, and by whether all, some or none of them are upstairs. There are six, and every world is in exactly one.
:::

# The theories

:::theorem "bd_hofmann" (lean := "BathroomDisjunction.Hofmann2025.bathroomOutcome_eq")
*Hofmann: flat update with propositional contexts.*

$$`\text{true} \iff \neg\exists x.\,B(x) \ \vee\ \exists x.\,(B(x) \wedge U(x)), \text{ and false otherwise}`
:::

:::theorem "bd_elliott" (lean := "BathroomDisjunction.Elliott2023.bathroomOutcome_eq")
*Elliott: bilateral update.* Truth and falsity are computed separately, so a sentence can be both.

$$`\begin{aligned}
\text{true} &\iff \neg\exists x.\,B(x) \ \vee\ \exists x.\,(B(x) \wedge U(x)) \\
\text{false} &\iff \exists x.\,(B(x) \wedge \neg U(x))
\end{aligned}`
:::

:::theorem "bd_elliott_exh" (lean := "BathroomDisjunction.Elliott2023.bathroomOutcomeExh_eq, BathroomDisjunction.Theory.outcome_eq")
*Elliott, asserted exhaustively.* A sentence is asserted relative to a question. At the question that distinguishes every world, which is the one in the table below,

$$`\begin{aligned}
\text{true} &\iff \forall x.\,(B(x) \to U(x)) \\
\text{false} &\iff \exists x.\,B(x) \wedge \forall x.\,(B(x) \to \neg U(x))
\end{aligned}`
:::

:::theorem "bd_ak" (lean := "BathroomDisjunction.AbneyKeshet2025.bathroomOutcome_eq")
*Abney and Keshet: a summation pronoun that presupposes uniqueness.* Truth and definedness are independent.

$$`\begin{aligned}
\text{defined} &\iff \text{there is at most one bathroom} \\
\text{true} &\iff \forall x.\,(B(x) \to U(x)), \text{ and false otherwise}
\end{aligned}`
:::

:::theorem "bd_chatain" (lean := "BathroomDisjunction.Chatain2025.bathroomOutcome_eq")
*Chatain: choice functions over witnesses.* The sentence is true if it is true under every choice of a bathroom, and false if it is false under every choice.

$$`\begin{aligned}
\text{true} &\iff \forall x.\,(B(x) \to U(x)) \\
\text{false} &\iff \exists x.\,B(x) \wedge \forall x.\,(B(x) \to \neg U(x))
\end{aligned}`
:::

# Predictions

{predictions Explorer.bathroom}

:::theorem "bd_table" (lean := "BathroomDisjunction.Theory.outcome_eq_predict")
The table gives the outcome of each theory at every world of every model with at least one individual.
:::

# Differences between the theories

:::theorem "bd_agree" (lean := "BathroomDisjunction.Theory.not_separates_of_atMostOne")
If there is at most one bathroom, all the theories agree.
:::

:::theorem "bd_several" (lean := "BathroomDisjunction.Theory.separates_several_iff")
If there are several bathrooms and all or none of them are upstairs, two theories differ only if one of them is Abney and Keshet's.
:::

:::theorem "bd_mixed" (lean := "BathroomDisjunction.Theory.separates_mixed_iff, BathroomDisjunction.Theory.outcome_elliottExh_eq_chatain")
If some bathrooms are upstairs and others are not, any two of the theories differ, except Elliott's exhaustive assertion and Chatain. Those two agree in every scenario of every model. (The strengthened version of Hofmann's theory, {bpref "bd_hofmann_exh"}[], goes with them.)
:::

:::theorem "bd_question" (lean := "BathroomDisjunction.elliottExh_mixed_whetherSome, BathroomDisjunction.elliottExh_mixed_whetherSomeNot")
*Question dependence in Elliott's theory.* With some bathrooms upstairs and some not, his exhaustive sentence is true if the question is whether some bathroom is upstairs, and false if the question is whether some bathroom isn't. Each holds as long as the question has a cell in which the sentence can be asserted.
:::

# Strengthened version of Hofmann's theory

Hofmann mentions that a pragmatic strengthening like Elliott's could derive the universal reading, and does not work it out. This section does, so it is an extension and not a claim of the paper.

:::theorem "bd_hofmann_exh" (lean := "BathroomDisjunction.hofmann_exh_not, BathroomDisjunction.Theory.outcome_hofmannExh_eq_chatain")
Strengthening the sentence against its negation has no effect in Hofmann's theory. Strengthening it against _there is a bathroom, and it isn't upstairs_ gives exactly Chatain's predictions, in every model.
:::

:::theorem "bd_alternatives" (lean := "BathroomAlternatives.downstairs_mem_IE, BathroomAlternatives.isntUpstairs_notMem_IE")
*Status of the alternative.* On Trinh and Haida's Atomicity constraint, _there is a bathroom, and it is downstairs_ is an alternative that can be innocently excluded. If the negated version and _every bathroom is upstairs_ are both alternatives, the negated version cannot be excluded.
:::

# Judgments

{judgments Explorer.bathroom}

# Assumptions

The predictions are computed by Lean from the formalized theories. They assume the following.

{assumptions Explorer.bathroom}

# Omissions

{uncovered Explorer.bathroom}

# References

{references "abney-keshet-2025, chatain-2025, chatain-spector-gregorio-2024, elliott-2023, elliott-sudo-2025, hofmann-2025, trinh-haida-2015"}
