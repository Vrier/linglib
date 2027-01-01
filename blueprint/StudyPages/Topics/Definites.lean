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

#doc (Manual) "Definite descriptions" =>
%%%
tag := "topic-definites"
file := "Definites"
htmlSplit := .never
%%%

_The king of France is bald_ is not true, since France has no king. Whether it is false is disputed.

*Point at issue.* Russell's definite asserts that there is exactly one king, and Strawson's presupposes it. The theories differ exactly where there is not exactly one ({bpref "df_part"}[]). An operator that turns undefined into false makes them the same theory ({bpref "df_assert"}[]).

*Status.* The theories are Linglib's formalizations of the papers and were not written by the papers' authors. Each definition and result is stated in ordinary notation, and the panel under it holds the Lean it stands for. Lean has checked the proof of every result, but not that the wording and formulas here say the same as the Lean. The theories have not yet been checked against the papers themselves.

# Scenarios

:::definition "df_scenarios" (lean := "DefiniteDescriptions.Scenario.Holds, DefiniteDescriptions.existsUnique_holds")
Let $`K` be the set of kings and $`B` the set of bald individuals. Exactly one of these holds: $`K` is empty; $`K = \{x\}` with $`x \in B`; $`K = \{x\}` with $`x \notin B`; or $`K` has at least two members.
:::

# The theories

:::definition "df_outcome" (lean := "DefiniteDescriptions.Theory.outcome")
*Outcomes by theory and form.* The negated sentence has two forms, with negation above the definite or below it.

* *Russell.* _The king is bald_ is true if there is exactly one king and he is bald, and false otherwise.
* *Strawson.* It is defined if there is exactly one king. It is then true if he is bald and false if he is not. Negation keeps the presupposition on either form.
* *Strawson with assertion.* Strawson's definite, with an operator on its clause that is true if the clause is true and false otherwise, as in Bochvar's logic.
:::

:::theorem "df_strawson" (lean := "DefiniteDescriptions.Theory.presup_eq_true_iff, DefiniteDescriptions.Theory.presup_eq_false, DefiniteDescriptions.Theory.presup_eq_undefined")
Strawson's sentence is true in the same cases as Russell's. It is false if there is one king and he is not bald, and undefined if there is not exactly one king.
:::

# Predictions

{predictions Explorer.definite}

:::theorem "df_table" (lean := "DefiniteDescriptions.Theory.outcome_eq_predict")
The table gives the outcome of each theory at every world of every model.
:::

# Differences between the theories

:::theorem "df_part" (lean := "DefiniteDescriptions.Theory.separates_russell_strawson_iff")
On each of the three forms, Russell and Strawson differ if and only if there is no king or there are several.
:::

:::theorem "df_assert" (lean := "DefiniteDescriptions.Theory.outcome_strawsonAssert")
Strawson's theory with the assertion operator is Russell's theory, on every form and in every model.
:::

# Judgments

{judgments Explorer.definite}

The judgment is on a denial, so Strawson's theory fits it only with something like the assertion operator.

# Assumptions

The predictions are computed by Lean from the formalized theories. They assume the following.

{assumptions Explorer.definite}

# Omissions

{uncovered Explorer.definite}

# References

{references "beaver-krahmer-2001, bochvar-1938, russell-1905, strawson-1950"}
