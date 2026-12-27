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

#doc (Manual) "Presupposition projection" =>
%%%
tag := "topic-projection"
file := "Projection"
htmlSplit := .never
%%%

_The king's son is bald_ presupposes that the king has a son. _The king has a son, and the king's son is bald_ does not: the first conjunct takes care of it.

*The question.* When does one part of a compound take care of what another part presupposes? Only when it comes first, or in either order? And do _and_ and _or_ behave alike? None of the three classic truth tables fits all four judgments below ({bpref "pp_none"}[]). An asymmetric _and_ with a symmetric _or_ does ({bpref "pp_mixed"}[]).

*How to read this page.* The theories are Linglib's formalizations of the papers and were not written by the papers' authors. Each definition and result is stated in ordinary notation, and the panel under it holds the Lean it stands for. Lean has checked the proof of every result, but not that the wording and formulas here say the same as the Lean. The theories have not yet been checked against the papers themselves.

# Scenarios

:::definition "pp_scenarios" (lean := "PresuppositionProjection.Scenario.Holds, PresuppositionProjection.existsUnique_holds")
The king has no son, or one son who is bald, or one son who isn't bald. Several sons are left out.
:::

# The theories

Each theory is a table for _and_ and _or_ with a third value, $`\#`, for presupposition failure.

:::definition "pp_tables" (lean := "PresuppositionProjection.Theory.conj, PresuppositionProjection.Theory.disj")
*When does failure of a part spread?*

* *Bochvar.* Always. If either part is $`\#`, the whole is $`\#`.
* *Peters.* Unless a part to the left settles the value. If $`p` is false, $`p \wedge q` is false whatever $`q` is, and if $`p` is true, $`p \vee q` is true. If $`p` is $`\#`, so is the whole.
* *Kleene.* Unless the other part settles the value, on either side. $`p \wedge q` is false if either part is false, and $`p \vee q` is true if either part is true.
:::

# Predictions

{predictions Explorer.projection}

:::theorem "pp_table" (lean := "PresuppositionProjection.Theory.outcome_eq_predict")
If the king has at most one son, the table gives the outcome of each theory at every world.
:::

# Where the theories part

Suppose that a compound is acceptable if and only if it does not presuppose what one of its parts says, here that there is a son.

:::theorem "pp_misses" (lean := "PresuppositionProjection.Theory.misses_bochvar, PresuppositionProjection.Theory.misses_peters, PresuppositionProjection.Theory.misses_kleene")
*What each table gets wrong.*

* Bochvar's misses three of the four judgments. It fits only the conjunction with the presupposition on the left.
* Peters's misses only the disjunction with the presupposition on the left.
* Kleene's misses only the conjunction with the presupposition on the left.
:::

:::theorem "pp_none" (lean := "PresuppositionProjection.Theory.not_exists_fits")
No table of the three fits all four judgments.
:::

:::theorem "pp_mixed" (lean := "PresuppositionProjection.Theory.fits_mixed")
Peters's conjunction together with Kleene's disjunction fits all four.
:::

# Judgments

{judgments Explorer.projection}

# What the predictions rest on

The predictions are computed by Lean from the formalized theories. They assume the following.

{assumptions Explorer.projection}

# Not in the tables

{uncovered Explorer.projection}

# References

{references "alonso-ovalle-menendez-benito-2010, bochvar-1938, elliott-2020, elliott-sudo-2025, kleene-1952, peters-1979, spector-2026"}
