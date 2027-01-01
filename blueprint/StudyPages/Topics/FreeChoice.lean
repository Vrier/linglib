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

#doc (Manual) "Free choice" =>
%%%
tag := "topic-free-choice"
file := "FreeChoice"
htmlSplit := .never
%%%

_You may have cake or ice cream_ conveys that you may have cake and that you may have ice cream. _You may not have cake or ice cream_ conveys that you may have neither. Classical disjunction under a possibility modal gives the second inference and not the first.

*Point at issue.* Free choice has been analysed as an implicature, as a presupposition, and as part of the semantics. All four theories below get both inferences. They part over the prohibition when just one option is allowed ({bpref "fc_justone"}[]), and over the permission when both options are allowed together ({bpref "fc_together"}[]).

A page on an earlier implicature account is {ref "kratzer-shimoyama-2002"}[Kratzer and Shimoyama 2002].

*Status.* The theories are Linglib's formalizations of the papers and were not written by the papers' authors. Each definition and result is stated in ordinary notation, and the panel under it holds the Lean it stands for. Lean has checked the proof of every result, but not that the wording and formulas here say the same as the Lean. The theories have not yet been checked against the papers themselves.

# Scenarios

:::definition "fc_scenarios" (lean := "FreeChoice.Scenario.Holds, FreeChoice.existsUnique_holds")
Write $`a` and $`b` for the two options and $`\Diamond a` for "$`a` is allowed". Every world is in exactly one of four scenarios.

$$`\begin{aligned}
\text{neither allowed} &: \neg\Diamond a \wedge \neg\Diamond b \\
\text{just one allowed} &: \neg(\Diamond a \leftrightarrow \Diamond b) \\
\text{each, not both together} &: \Diamond a \wedge \Diamond b \wedge \neg\Diamond(a \wedge b) \\
\text{both together allowed} &: \Diamond(a \wedge b)
\end{aligned}`
:::

# The theories

The results below assume that the two options are independent: some worlds allow only the first, some only the second, some each but not both together, and some neither.

:::theorem "fc_fox" (lean := "FreeChoice.Fox2007.mayOutcome_eq, FreeChoice.Fox2007.mayNotOutcome_eq")
*Fox: recursive exhaustification.* The sentence is exhaustified twice over $`\{\Diamond(a \vee b), \Diamond a, \Diamond b, \Diamond(a \wedge b)\}`. It is true if the result is true, and false if the literal meaning is false.

$$`\begin{aligned}
\text{permission true} &\iff \Diamond a \wedge \Diamond b \wedge \neg\Diamond(a \wedge b) \\
\text{permission false} &\iff \neg\Diamond a \wedge \neg\Diamond b
\end{aligned}`

Exhaustification adds nothing to the prohibition, which is true if neither option is allowed and false otherwise.
:::

:::theorem "fc_barlevfox" (lean := "FreeChoice.BarLevFox2020.mayOutcome_eq, FreeChoice.BarLevFox2020.mayNotOutcome_eq")
*Bar-Lev and Fox: innocent inclusion.* One exhaustification, which negates the alternatives that can be innocently excluded and then asserts those that can be innocently included. The truth conditions of both sentences come out as in {uses "fc_fox"}[].
:::

:::theorem "fc_delpinal" (lean := "FreeChoice.DelPinalBassiSauerland2024.mayOutcome_eq, FreeChoice.DelPinalBassiSauerland2024.mayNotOutcome_eq")
*Del Pinal, Bassi and Sauerland: presuppositional exhaustification.* What exhaustification includes is presupposed: the options are alike.

$$`\begin{aligned}
\text{defined} &\iff (\Diamond a \leftrightarrow \Diamond b) \\
\text{permission true} &\iff \Diamond a \wedge \Diamond b \\
\text{permission false} &\iff \neg\Diamond a \wedge \neg\Diamond b
\end{aligned}`

Negation keeps the presupposition and swaps true and false.
:::

:::theorem "fc_aloni" (lean := "FreeChoice.Aloni2022.mayOutcome_eq, FreeChoice.Aloni2022.mayNotOutcome_eq")
*Aloni: neglect of the empty state.* Formulas are supported or rejected by information states, and speakers neglect the empty state, so each disjunct has to be a live possibility.

$$`\begin{aligned}
\text{permission true} &\iff \Diamond a \wedge \Diamond b \\
\text{permission false} &\iff \neg\Diamond a \wedge \neg\Diamond b
\end{aligned}`

Negation swaps support and rejection, so the prohibition is true where the permission is false and false where it is true.
:::

# Predictions

{predictions Explorer.freeChoice}

:::theorem "fc_table" (lean := "FreeChoice.Theory.outcome_eq_predict")
If the two options are independent of each other, the table gives the outcome of each theory at every world of every model.
:::

# Differences between the theories

:::theorem "fc_justone" (lean := "FreeChoice.Theory.separates_mayNot_justOne_iff, FreeChoice.Theory.not_separates_mayNot")
*The prohibition with just one option allowed* tells every two theories apart, except Fox from Bar-Lev and Fox. In no other scenario does the prohibition tell any two apart.
:::

:::theorem "fc_together" (lean := "FreeChoice.Theory.separates_may_together_iff, FreeChoice.not_true_of_relevant")
*The permission with both options allowed together* tells the two implicature theories from the other two. This rests on whether _you may have cake and ice cream_ is a relevant alternative. If it is relevant for Del Pinal, Bassi and Sauerland too, their sentence is not true there either.
:::

:::theorem "fc_same" (lean := "FreeChoice.Theory.not_separates_fox_barLevFox")
Fox's theory and Bar-Lev and Fox's agree on both sentences in every scenario, so these sentences cannot decide between them.
:::

# Judgments

{judgments Explorer.freeChoice}

*Missing judgment.* Linglib has no judgment on _you may not have cake or ice cream_ said to someone who is allowed just one of the two. The theories differ on whether it is false or neither true nor false.

# Assumptions

The predictions are computed by Lean from the formalized theories. They assume the following.

{assumptions Explorer.freeChoice}

# Omissions

{uncovered Explorer.freeChoice}

# References

{references "aloni-2022, bar-lev-fox-2020, delpinal-bassi-sauerland-2024, fox-2007"}
