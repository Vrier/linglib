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

#doc (Manual) "Plural definites and homogeneity" =>
%%%
tag := "topic-plurals"
file := "PluralDefinites"
htmlSplit := .never
%%%

_The kids laughed_ conveys that all of them did. _The kids didn't laugh_ conveys that none did. If only some of them laughed, neither sentence seems simply true or simply false.

*The question.* Is this gap part of the meaning of plural predication, an implicature, or a presupposition? The positive sentence sets only the presuppositional theory apart from the rest ({bpref "pl_positive"}[]). The negated one sets the implicature theories apart too, if negation takes scope over the plural ({bpref "pl_negated"}[]).

*How to read this page.* The theories are Linglib's formalizations of the papers and were not written by the papers' authors. Each definition and result is stated in ordinary notation, and the panel under it holds the Lean it stands for. Lean has checked the proof of every result, but not that the wording and formulas here say the same as the Lean. The theories have not yet been checked against the papers themselves.

# Scenarios

:::definition "pl_scenarios" (lean := "PluralDefinites.Scenario.Holds, PluralDefinites.existsUnique_holds")
Let $`X` be the kids and $`P` the property of having laughed.

$$`\begin{aligned}
\text{all of them} &: \forall x \in X.\ P(x) \\
\text{some, not all} &: (\exists x \in X.\ P(x)) \wedge (\exists x \in X.\ \neg P(x)) \\
\text{none of them} &: \forall x \in X.\ \neg P(x)
\end{aligned}`
:::

# The theories

The five agree on when the positive sentence is true and false:

$$`\text{true} \iff \forall x \in X.\ P(x) \qquad\qquad \text{false} \iff \forall x \in X.\ \neg P(x)`

This holds for any plurality of at least two, given worlds that keep its members apart. The theories differ in why, in what is said of the middle case, and in what negation does.

:::theorem "pl_kriz" (lean := "PluralDefinites.Kriz2016.pluralOutcome_eq, PluralDefinites.Kriz2016.notPluralOutcome_eq")
*Križ: a third truth value.* Plural predication is trivalent, and the third value is not presupposition failure. Negation swaps true and false and keeps the gap.
:::

:::theorem "pl_krizspector" (lean := "PluralDefinites.KrizSpector2021.pluralOutcome_eq, PluralDefinites.KrizSpector2021.notPluralOutcome_eq")
*Križ and Spector: underspecification.* The sentence has a set of candidate interpretations. It is true if all of them are true and false if all of them are false. Negation applies within each candidate, so the results are those of {uses "pl_kriz"}[].
:::

:::theorem "pl_magri" (lean := "PluralDefinites.Magri2014.pluralOutcome_eq, PluralDefinites.Magri2014.notPluralOutcome_eq")
*Magri: double strengthening.* The literal meaning is existential, $`\exists x \in X.\ P(x)`, and is strengthened to the universal one. Under negation there is nothing to strengthen:

$$`\text{negated sentence true} \iff \forall x \in X.\ \neg P(x), \text{ and false otherwise}`
:::

:::theorem "pl_barlev" (lean := "PluralDefinites.BarLev2021.pluralOutcome_eq, PluralDefinites.BarLev2021.notPluralOutcome_eq")
*Bar-Lev: innocent inclusion.* The literal meaning is existential, and exhaustification includes its subdomain alternatives, which gives the universal one. The negated sentence is as in {uses "pl_magri"}[].
:::

:::theorem "pl_guerriniwehbe" (lean := "PluralDefinites.GuerriniWehbe2025.pluralOutcome_eq, PluralDefinites.GuerriniWehbe2025.notPluralOutcome_eq")
*Guerrini and Wehbe: a presupposition.* Exhaustification of the existential meaning presupposes homogeneity:

$$`\text{defined} \iff (\forall x \in X.\ P(x)) \vee (\forall x \in X.\ \neg P(x))`

Negation keeps the presupposition.
:::

# Predictions

{predictions Explorer.plural}

:::theorem "pl_table" (lean := "PluralDefinites.Theory.outcome_eq_predict")
For any plurality of at least two, and worlds that keep its members apart, the table gives the outcome of each theory at every world.
:::

# Where the theories part

:::theorem "pl_positive" (lean := "PluralDefinites.Theory.separates_mixed_iff")
Suppose that only some of the kids laughed. *The positive sentence*, and the negated one with the plural above negation, then tell two theories apart if and only if one of them is Guerrini and Wehbe's.
:::

:::theorem "pl_negated" (lean := "PluralDefinites.Theory.not_separates_negPlural_iff")
In the same scenario, *the negated sentence with negation above the plural* sorts the theories into three groups: Križ with Križ and Spector, Magri with Bar-Lev, and Guerrini and Wehbe.
:::

:::theorem "pl_bynegation" (lean := "PluralDefinites.outcomeByNegation_eq_predict")
*What counts as false matters.* Suppose that on the implicature theories a sentence is false only if its strengthened negation is true. Then Magri's and Bar-Lev's theories have exactly the predictions of Križ's.
:::

:::theorem "pl_nonmaximal" (lean := "PluralDefinites.nonMaximal_negation")
*Exceptions under negation.* Take the negated sentence with negation above the plural, and ask for a reading on which it is true though a few of the kids laughed. Križ's theory and Križ and Spector's allow one if the issue is suitable. Bar-Lev's and Guerrini and Wehbe's allow none, whatever the alternatives.
:::

# Judgments

{judgments Explorer.plural}

# What the predictions rest on

The predictions are computed by Lean from the formalized theories. They assume the following.

{assumptions Explorer.plural}

# Not in the tables

{uncovered Explorer.plural}

# References

{references "bar-lev-2021, guerrini-wehbe-2025, kriz-2016, kriz-chemla-2015, kriz-spector-2021, magri-2014"}
