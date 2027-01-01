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

#doc (Manual) "Embedded questions" =>
%%%
tag := "topic-knowing-who"
file := "KnowingWho"
htmlSplit := .never
%%%

_Bill knows who called_ is true only if Bill knows an answer to the question _who called_. The theories differ on which answer.

*Point at issue.* Bill has to know of some caller, of every caller, or of everyone, whether they called or not. Each two of the theories come apart in some scenario ({bpref "kw_gs_part"}[], {bpref "kw_ms_part"}[]). None of them mentions false beliefs, which also matter to the judgments ({bpref "kw_janna"}[]).

*Status.* The theories are Linglib's formalizations of the papers and were not written by the papers' authors. Each definition and result is stated in ordinary notation, and the panel under it holds the Lean it stands for. Lean has checked the proof of every result, but not that the wording and formulas here say the same as the Lean. The theories have not yet been checked against the papers themselves.

# Scenarios

:::definition "kw_scenarios" (lean := "KnowingWho.Scenario.Holds, KnowingWho.existsUnique_holds")
Write $`C(x)` for "$`x` called" and $`\mathrm{K}\,p` for "Bill knows $`p`". The scenarios are sorted by whether anyone called and by which of these hold.

$$`\begin{aligned}
\text{he knows a caller} &: \exists x.\ C(x) \wedge \mathrm{K}\,C(x) \\
\text{he knows all the callers} &: \forall x.\ C(x) \to \mathrm{K}\,C(x) \\
\text{he knows the others didn't} &: \forall x.\ \neg C(x) \to \mathrm{K}\,\neg C(x)
\end{aligned}`
:::

# The theories

:::theorem "kw_ms" (lean := "KnowingWho.Theory.knows_mentionSome_iff")
*Mention-some.* Bill knows some true answer.

$$`\exists x.\ C(x) \wedge \mathrm{K}\,C(x)`
:::

:::theorem "kw_karttunen" (lean := "KnowingWho.Theory.knows_karttunen_iff_of_exists, KnowingWho.Theory.knows_karttunen_iff_of_not_exists")
*Karttunen: weakly exhaustive.* Bill knows every true answer. If someone called, that is

$$`\forall x.\ C(x) \to \mathrm{K}\,C(x)`

If nobody called, he has to know that nobody did.
:::

:::theorem "kw_gs" (lean := "KnowingWho.Theory.knows_gs_iff")
*Groenendijk and Stokhof: strongly exhaustive.* Bill knows which cell of the partition is the actual one.

$$`\forall x.\ (C(x) \to \mathrm{K}\,C(x)) \wedge (\neg C(x) \to \mathrm{K}\,\neg C(x))`
:::

# Predictions

{predictions Explorer.knowingWho}

:::theorem "kw_table" (lean := "KnowingWho.Theory.outcome_eq_predict")
The table gives the outcome of each theory in every model.
:::

# Differences between the theories

:::theorem "kw_gs_part" (lean := "KnowingWho.Theory.separates_gs_iff")
Karttunen and Groenendijk and Stokhof differ only if someone called and Bill knows all the callers but not that they are all.
:::

:::theorem "kw_ms_part" (lean := "KnowingWho.Theory.separates_mentionSome_iff")
The mention-some reading and Karttunen's theory differ in two cases: Bill knows some callers and not all, or nobody called and he knows it.
:::

:::theorem "kw_whonot" (lean := "KnowingWho.Theory.not_knows_and_not_knows_compl, KnowingWho.Theory.knows_and_not_knows_compl")
_Bill knows who called, but he doesn't know who didn't_ is a contradiction on Groenendijk and Stokhof's theory, and consistent on the other two.
:::

:::theorem "kw_janna" (lean := "KnowingWho.janna_red")
*False beliefs.* No theory here fits both the judgment about Janna and the one about Red below. The two are in the same scenario, and differ only in that Red has a false belief.
:::

# Judgments

{judgments Explorer.knowingWho}

# Assumptions

The predictions are computed by Lean from the formalized theories. They assume the following.

{assumptions Explorer.knowingWho}

# Omissions

{uncovered Explorer.knowingWho}

# References

{references "belnap-1982, george-2011, groenendijk-stokhof-1984, karttunen-1977"}
