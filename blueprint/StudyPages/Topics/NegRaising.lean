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

#doc (Manual) "Neg-raising" =>
%%%
tag := "topic-neg-raising"
file := "NegRaising"
htmlSplit := .never
%%%

_Bill doesn't think that Mary left_ conveys that Bill thinks she didn't leave. Literally it should leave open that he has no opinion.

*Point at issue.* That Bill has an opinion is a presupposition on some theories and an implicature on others. The theories agree wherever he has one ({bpref "nr_part"}[]). Two attitude verbs under one negation tell them apart on judgments that have been reported ({bpref "nr_stack"}[]).

*Status.* The theories are Linglib's formalizations of the papers and were not written by the papers' authors. Each definition and result is stated in ordinary notation, and the panel under it holds the Lean it stands for. Lean has checked the proof of every result, but not that the wording and formulas here say the same as the Lean. The theories have not yet been checked against the papers themselves.

# Scenarios

:::definition "nr_scenarios" (lean := "NegatedAttitudes.Scenario.Holds, NegatedAttitudes.existsUnique_holds")
Write $`\Box p` for "$`p` is true in every world compatible with Bill's beliefs", with $`p` the proposition that Mary left. If his beliefs are consistent, exactly one of these holds.

$$`\begin{aligned}
\text{he thinks she left} &: \Box p \\
\text{he thinks she didn't} &: \Box\neg p \\
\text{he has no opinion} &: \neg\Box p \wedge \neg\Box\neg p
\end{aligned}`
:::

# The theories

:::theorem "nr_gajewski" (lean := "NegatedAttitudes.Gajewski2007.thinkOutcome_eq, NegatedAttitudes.Gajewski2007.notThinkOutcome_eq")
*Gajewski: the excluded middle as a presupposition.*

$$`\begin{aligned}
\text{defined} &\iff \Box p \vee \Box\neg p \\
\lex{Bill thinks that Mary left}\text{ is true} &\iff \Box p \\
\lex{Bill doesn't think that Mary left}\text{ is true} &\iff \Box\neg p
\end{aligned}`
:::

:::theorem "nr_theiler" (lean := "NegatedAttitudes.TheilerEtAl2019.thinkOutcome_eq_gajewski, NegatedAttitudes.TheilerEtAl2019.notThinkOutcome_eq_gajewski")
*Theiler, Roelofsen and Aloni: one entry for declarative and interrogative complements.* With a declarative complement the predictions are those of {uses "nr_gajewski"}[], in every model.
:::

:::theorem "nr_romoli" (lean := "NegatedAttitudes.Romoli2013b.thinkOutcome_eq, NegatedAttitudes.Romoli2013b.notThinkOutcome_eq")
*Romoli: the excluded middle as an alternative.* The positive sentence is true if $`\Box p` and false otherwise. The negated sentence literally says $`\neg\Box p`. Denying its alternative strengthens it to $`\Box\neg p`.

$$`\begin{aligned}
\lex{Bill doesn't think that Mary left}\text{ is true} &\iff \Box\neg p \\
\text{it is false} &\iff \Box p
\end{aligned}`
:::

# Predictions

{predictions Explorer.negRaising}

:::theorem "nr_table" (lean := "NegatedAttitudes.Theory.outcome_eq_predict")
If Bill's beliefs are consistent, the table gives the outcome of each theory at every world of every model.
:::

# Differences between the theories

:::theorem "nr_part" (lean := "NegatedAttitudes.Theory.separates_iff")
Two theories differ on one of these sentences only if Bill has no opinion and one of the two is Romoli's. There both sentences tell them apart.
:::

:::theorem "nr_lowers" (lean := "NegatedAttitudes.lowers_iff, NegatedAttitudes.antiAdditive_iff")
*Two attitudes under one negation.* In _I don't believe John wanted …_ the negation reaches the lowest clause on Gajewski's theory and on Romoli's. In _I don't want John to believe …_ it does so only on Romoli's. The lowest clause is an anti-additive environment in the same cases.
:::

:::theorem "nr_stack" (lean := "NegatedAttitudes.stack_iff")
Suppose that a strict polarity item is acceptable exactly in an anti-additive environment. Then Gajewski's theory fits the two judgments below, and Romoli's alternatives on their own do not.
:::

# Judgments

{judgments Explorer.negRaising}

*Missing judgment.* Linglib has no judgment on _Bill thinks that Mary left_ when Bill has no opinion. The theories differ on whether it is false or neither true nor false.

# Assumptions

The predictions are computed by Lean from the formalized theories. They assume the following.

{assumptions Explorer.negRaising}

# Omissions

{uncovered Explorer.negRaising}

# References

{references "gajewski-2007, romoli-2013b, theiler-etal-2019"}
