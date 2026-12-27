module

public import VersoManual
public import VersoBlueprint
public import Studies.KratzerShimoyama2002
public import StudyPages.Example
public import StudyPages.Source
public meta import StudyPages.Source

open Verso.Genre
open Verso.Genre.Manual
open Informal
open StudyPages
open scoped KratzerShimoyama2002 ModalLogic

set_option verso.blueprint.autoDeps true
set_option verso.blueprint.foldCodeBlocks true

tex_prelude r#"
\newcommand{\sem}[1]{[\![#1]\!]}
\newcommand{\opE}{[\exists]}
\newcommand{\opA}{[\forall]}
\newcommand{\opN}{[\mathrm{Neg}]}
\newcommand{\acc}{\mathrel{R}}
\newcommand{\claim}{c}
\newcommand{\lex}[1]{\textit{#1}}
"#

#doc (Manual) "Kratzer and Shimoyama (2002): Indeterminate pronouns" =>
%%%
tag := "kratzer-shimoyama-2002"
shortTitle := "Kratzer and Shimoyama 2002"
file := "KratzerShimoyama2002"
htmlSplit := .never
%%%

*Source.* Angelika Kratzer and Junko Shimoyama. Indeterminate pronouns: The view from Japanese. In Yukio Otsu (ed.), _Proceedings of the Third Tokyo Conference on Psycholinguistics_, 1–25. Tokyo: Hituzi Syobo, 2002. Reprinted 2017, [doi:10.1007/978-3-319-10106-4\_7](https://doi.org/10.1007/978-3-319-10106-4_7). Example and section numbers are those of the 2002 manuscript.

*What is shown.* Expressions denote sets of alternatives, and _irgendein_ denotes the widest such set. The free choice inference of _irgendein_ under a modal is then an implicature, which follows from asking why the speaker chose the widest set. It is derived for possibility modals ({bpref "possibly_fc"}[]) and necessity modals ({bpref "necessarily_fc"}[]), and shown to add nothing under negation ({bpref "negated"}[]).

*How to read this page.* It describes Linglib's formalization of the paper and was not written by the paper's authors. Each definition and result is stated in ordinary notation. The panel under it holds the Lean it stands for. Lean has checked the proof of every result listed there. It has not checked that the wording and the formulas on this page say the same as the Lean, so where the two seem to differ, the Lean is what was proved.

# Notation

Worlds are $`w, v`, propositions are $`p, q`, and sets of propositional alternatives are $`A, S`. $`w \acc v` says that $`v` is accessible from $`w`.

:::table +header
* * Here
  * Lean
  * Meaning
* * $`\opE A`
  * `[∃] A`
  * the proposition that some alternative in $`A` is true, as a singleton set
* * $`\opA A`
  * `[∀] A`
  * the proposition that every alternative in $`A` is true, as a singleton set
* * $`\opN A`
  * `[Neg] A`
  * the proposition that no alternative in $`A` is true, as a singleton set
* * $`\Diamond p`
  * `◇[R] p`
  * $`p` is true at some accessible world
* * $`\Box p`
  * `□[R] p`
  * $`p` is true at every accessible world
* * $`\Diamond A`
  * `possibly R A`
  * what a possibility modal says of the alternatives $`A`
* * $`\Box A`
  * `necessarily R A`
  * what a necessity modal says of the alternatives $`A`
* * $`A \setminus S`
  * `A \ S`
  * the alternatives in $`A` that are not in $`S`
:::

# Alternatives and the operators that close them

Function application is pointwise. If $`\sem{\alpha}` is a set of functions and $`\sem{\beta}` a set of arguments, then $`\sem{\alpha\,\beta} = \{f(x) \mid f \in \sem{\alpha},\ x \in \sem{\beta}\}`.

:::definition "closure" (lean := "KratzerShimoyama2002.opExists, KratzerShimoyama2002.opForall, KratzerShimoyama2002.opNeg")
*Sentential operators.* Let $`A` be a set of propositional alternatives.

$$`\begin{aligned}
\opE A &= \{\lambda w.\ \exists p \in A.\ p(w)\} \\
\opA A &= \{\lambda w.\ \forall p \in A.\ p(w)\} \\
\opN A &= \{\lambda w.\ \neg\exists p \in A.\ p(w)\}
\end{aligned}`

{definitions KratzerShimoyama2002 "opExists, opForall, opNeg"}
:::

:::theorem "stacking" (lean := "KratzerShimoyama2002.opForall_opExists, KratzerShimoyama2002.opExists_opForall")
*Only the lowest operator matters* (4). A second operator over a closed set has nothing left to quantify over.

$$`\opA\,\opE A = \opE A \qquad\qquad \opE\,\opA A = \opA A`
:::

:::proof "stacking"
$`\opE A` has one member, and “some member is true” and “every member is true” agree on a set with one member.
:::

:::definition "dare" (lean := "KratzerShimoyama2002.alternatives, KratzerShimoyama2002.nemutta")
*Indeterminates.* An indeterminate denotes the individuals of its ontological category, so $`\sem{\lex{dare}}^{w} = \{x \mid x \text{ is human in } w\}`. An ordinary verb denotes a singleton, $`\sem{\lex{nemutta}} = \{\lambda x \lambda w.\ x \text{ slept in } w\}`.

{definitions KratzerShimoyama2002 "alternatives, nemutta"}
:::

:::theorem "dare_ka_mo" (lean := "KratzerShimoyama2002.dare_ka, KratzerShimoyama2002.dare_mo")
*_Dare-ka nemutta_ and _dare-mo nemutta_* (§2). With $`\sem{\lex{dare nemutta}}` the set of propositions “$`x` slept” for $`x` human,

$$`\begin{aligned}
\opE\,\sem{\lex{dare nemutta}}^{w} &= \{\lambda w'.\ \exists x.\ x \text{ is human in } w \wedge x \text{ slept in } w'\} \\
\opA\,\sem{\lex{dare nemutta}}^{w} &= \{\lambda w'.\ \forall x.\ x \text{ is human in } w \to x \text{ slept in } w'\}
\end{aligned}`
:::

# _Irgend-_ and modals

{examples KratzerShimoyama2002 "ex16, ex17"}

:::definition "irgend" (lean := "KratzerShimoyama2002.ein, KratzerShimoyama2002.irgend")
*_Irgend-_ widens.* _Ein Mann_ has a contextual domain $`D`, and _irgend-_ collects the alternatives for every choice of $`D`.

$$`\sem{\lex{ein Mann}}_D = \{x \mid x \text{ is a man} \wedge x \in D\}
\qquad
\sem{\lex{irgend-}\,\alpha} = \bigcup_{D} \sem{\alpha}_D`

{definitions KratzerShimoyama2002 "ein, irgend"}
:::

:::theorem "irgend_ein" (lean := "KratzerShimoyama2002.irgend_ein")
_Irgendein Mann_ denotes all the men: $`\sem{\lex{irgendein Mann}} = \{x \mid x \text{ is a man}\}`.
:::

:::definition "modals" (lean := "KratzerShimoyama2002.possibly, KratzerShimoyama2002.necessarily")
*Modals over alternatives* (§7).

$$`\begin{aligned}
\Diamond A &= \lambda w.\ \exists v.\ w \acc v \wedge \exists p \in A.\ p(v) \\
\Box A &= \lambda w.\ \forall v.\ w \acc v \to \exists p \in A.\ p(v)
\end{aligned}`

{definitions KratzerShimoyama2002 "possibly, necessarily"}
:::

:::definition "distribution" (lean := "KratzerShimoyama2002.distribution")
*Distribution requirement.* Every alternative is a live option.

$$`\mathrm{Distr}(A) = \lambda w.\ \forall p \in A.\ \Diamond p\,(w)`

For (16) and (17): you can borrow the algebra book, and you can borrow the biology book.

{definitions KratzerShimoyama2002 "distribution"}
:::

:::theorem "not_entailed" (lean := "KratzerShimoyama2002.not_distribution_of_muss")
*The requirement is not entailed* (§6). There are a model, a set $`A` and a world where $`\Box A` is true and $`\mathrm{Distr}(A)` is false.
:::

:::proof "not_entailed"
Take two worlds, each accessible only from itself, and let each of the two alternatives be true at just one of them. At either world some alternative is necessary, and the other is not possible.
:::

# Free choice as an implicature

The hearer asks why the speaker made the claim over $`A` when a narrower $`S` was available. Here $`\claim` stands for the claim made over a set of alternatives, such as $`\Diamond` or $`\Box`.

:::definition "reason" (lean := "KratzerShimoyama2002.Reason")
*Reasons for choosing the wider set* $`A` over $`S` (§8). At $`w` at least one of these holds:

1. The claim over $`A` is stronger: $`\claim(A)` entails $`\claim(S)`, and not the other way round.
2. The claim over $`S` is false: $`\neg\,\claim(S)(w)`.
3. The exhaustivity inference of the claim over $`S` is false. That inference is $`\neg\,\claim(A \setminus S)`, so this reason is $`\claim(A \setminus S)(w)`.

{definitions KratzerShimoyama2002 "Reason"}
:::

:::definition "implicature" (lean := "KratzerShimoyama2002.implicature")
*The implicature* of $`\claim(A)` is that there is a reason for choosing $`A` over $`S`, for every $`S \subsetneq A`.

{definitions KratzerShimoyama2002 "implicature"}
:::

:::theorem "pairs" (lean := "KratzerShimoyama2002.implicature_possibly_pair, KratzerShimoyama2002.implicature_necessarily_pair")
*Two alternatives*, as in (16) and (17). For $`p \neq q`,

$$`\begin{aligned}
\text{the implicature of } \Diamond\{p, q\} \text{ at } w &\iff (\Diamond p\,(w) \leftrightarrow \Diamond q\,(w)) \\
\text{the implicature of } \Box\{p, q\} \text{ at } w &\iff (\Box p\,(w) \leftrightarrow \Box q\,(w))
\end{aligned}`
:::

:::proof "pairs"
Widening makes both claims weaker, so the first reason never applies. For $`S = \{p\}` what remains is “if $`\claim\{p\}` then $`\claim\{q\}`”, and for $`S = \{q\}` the converse. For $`S = \emptyset` the claim over $`S` implies the claim over $`A`, so there is always a reason.
:::

:::theorem "possibly_fc" (lean := "KratzerShimoyama2002.possibly_and_implicature_iff")
*Possibility modals.* The claim together with its implicature amounts to free choice.

$$`\Diamond A \text{ and its implicature hold at } w \iff A \neq \emptyset \text{ and } \mathrm{Distr}(A)(w)`
:::

:::proof "possibly_fc"
If $`\Diamond A` is true, some alternative $`q` is possible. Take any other alternative $`p`. The claim over $`A \setminus \{p\}` is true because of $`q`, so the reason for not making it must be that $`\Diamond p` is true. Conversely, if every alternative is possible, then $`\Diamond A` holds because $`A` is not empty, and every $`S \subsetneq A` leaves out a possible alternative, which makes the third reason hold.
:::

:::theorem "necessarily_fc" (lean := "KratzerShimoyama2002.distribution_of_necessarily")
*Necessity modals.* Suppose some world is accessible from $`w`. If $`\Box A` and its implicature hold at $`w`, then $`\mathrm{Distr}(A)(w)`.
:::

:::proof "necessarily_fc"
Take an alternative $`p`. If $`\Box(A \setminus \{p\})` is true, the reason for not claiming it must be that $`\Box p` is true, and then $`p` is possible because some world is accessible. If it is false, some accessible world makes no alternative other than $`p` true. Since $`\Box A` is true, $`p` is true there.
:::

{examples KratzerShimoyama2002 "ex18"}

:::theorem "negated" (lean := "KratzerShimoyama2002.implicature_not_possibly")
*Under negation* (18). If $`\neg\Diamond A` is true at $`w`, its implicature is true at $`w` as well. The implicature therefore adds nothing to what is said.
:::

:::proof "negated"
If no alternative in $`A` is possible, none in $`A \setminus S` is, so the third reason holds for every $`S`.
:::

# Selectivity and intervention

:::definition "checked" (lean := "KratzerShimoyama2002.Checked, KratzerShimoyama2002.operator, KratzerShimoyama2002.aboveWh")
*Checking* (§9). An uninterpretable feature is checked if the nearest operator above it matches. _Irgendein_ carries $`\opE` and an in situ _wh_-phrase carries $`[\mathrm{Q}]`. Which operator each intervener carries is an assumption of the analysis: _nicht_ carries $`\opN`; _nie_, _niemand_, _fast jeder_, _(irgend)jemand_ and _auf keinen Fall_ carry $`\opE`; _der Hans_ and _damals_ carry none.

{definitions KratzerShimoyama2002 "Checked, operator, aboveWh"}
:::

With the intervener above the _wh_-phrase:

{examples KratzerShimoyama2002 "ex23a, ex23b, ex23c, ex23d, ex23e, ex23f, ex23g" (gloss := false)}

With the _wh_-phrase scrambled over the intervener:

{examples KratzerShimoyama2002 "ex24a, ex24b, ex24c, ex24d, ex24e" (gloss := false)}

:::theorem "beck" (lean := "KratzerShimoyama2002.rows_beck")
*Intervention.* In every example of (23) and (24), the question is acceptable exactly when the $`[\mathrm{Q}]` of its in situ _wh_-phrase is checked.
:::

{examples KratzerShimoyama2002 "ex12, ex21"}

:::theorem "irgendein_neg" (lean := "KratzerShimoyama2002.rows_irgendein")
*_Irgendein_ under negative operators.* In (12), (18) and (21), the sentence is acceptable exactly when the $`\opE` of _irgendein_ is checked against the negative operator.
:::

# Choices made in the formalization

* A modal is defined for a fixed set of alternatives. The paper evaluates the alternatives in the scope of the modal at the world of the modal.
* “Stronger” in the first reason is strict entailment between the two claims.
* The exhaustivity inference of a claim over $`S` is taken to be the negation of the same claim over $`A \setminus S`.
* The result for necessity modals assumes that some world is accessible. Without it $`\Box A` would be true trivially and nothing would be possible.
