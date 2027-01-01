module

public import VersoManual
public import VersoBlueprint
public import Linglib.Semantics.Mereology.Atomic
public import Linglib.Semantics.Mereology.Classical
public import Linglib.Semantics.Mereology.Relation
public import Linglib.Semantics.Plurality.Algebra
public import Linglib.Semantics.Plurality.Groups
public import Linglib.Semantics.Plurality.Homogeneity
public import Linglib.Semantics.Plurality.Multiplicity
public import Linglib.Semantics.Plurality.Reciprocal
public import Studies.Champollion2017
public import Studies.Krifka1989
public import Studies.Krifka1998
public import Studies.Sternefeld1998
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

#doc (Manual) "Plurality and part-whole structure" =>
%%%
tag := "area-plurality"
file := "Plurality"
htmlSplit := .never
%%%

Definitions shared by theories of plurals such as _the boys_, mass nouns such as _water_ and the events they combine with, the main results about them, and the points on which the theories differ. The individuals are ordered by a part relation, and a plurality is the sum of its members.

The accounts below share this structure. They differ on distributivity ({bpref "pa_distributivity"}[]), on groups ({bpref "pa_groups"}[]), on reciprocals ({bpref "pa_cumulation_reciprocal"}[]), on the meaning of plural number ({bpref "pa_multiplicity"}[]), and on the source of homogeneity ({bpref "pa_homogeneity"}[]).

The definitions are Linglib's, and the theories are its formalisations of the papers, made without the papers' authors. The panel under each definition or result contains the corresponding Lean. Lean has checked the proof of every result. The match between the Lean and the wording and formulas on this page is unchecked, as is the match between the page and the papers.

# Parts and sums

$`x \leq y` says that $`x` is a part of $`y`, and $`x \sqcup y` is the sum of $`x` and $`y`. The part relation is a partial order.

:::definition "pa_overlap" (lean := "Mereology.Overlap, Mereology.WeakSupplementation, Mereology.StrongSupplementation")
Two individuals *overlap* if they have a part in common.

*Weak supplementation.* If $`x` is a proper part of $`y`, some part of $`y` does not overlap $`x`.

*Strong supplementation.* If $`y` is not a part of $`x`, some part of $`y` does not overlap $`x`.
:::

{definitions Linglib.Semantics.Mereology.Supplementation "WeakSupplementation, StrongSupplementation"}

:::theorem "pa_classical" (lean := "Mereology.IsClassical, Mereology.IsFusion, Mereology.isClassical_iff_existsUnique, Mereology.isClassical_iff_weak")
*Classical extensional mereology.* The following are equivalent for a partial order.

* Every nonempty set of individuals has a least upper bound, and whenever $`x` is not a part of $`y` there is a remainder, whose parts are the parts of $`x` that do not overlap $`y`.
* Every nonempty set of individuals has exactly one fusion, where a fusion of a set has every member as a part, and each part of the fusion overlaps some member.
* Weak supplementation holds, and every nonempty set has a fusion.
:::

:::theorem "pa_boolean" (lean := "Mereology.isClassical_subtype_ne_bot")
*Boolean models.* A complete Boolean algebra without its least element is a classical mereology. An example is the set of nonempty subsets of a set, ordered by inclusion.
:::

:::definition "pa_atoms" (lean := "Mereology.atomsBelow, Mereology.atomCount")
An *atom* is an individual with no proper part, other than a null individual if there is one. The singular noun _boy_ holds of atoms. The *number* of an individual is the number of its atomic parts.
:::

:::theorem "pa_sets" (lean := "Mereology.isAtom_finset_iff_card_eq_one, Mereology.atomCount_finset, Mereology.isAtomistic_iff_isAtomic_and_strongSupplementation")
*Pluralities as sets.* If pluralities are finite sets and sum is union, the atoms are the sets with one member, and the number of a plurality is its number of members.

In general, every individual is the sum of its atoms if and only if every individual other than the null one has an atomic part and strong supplementation holds of these individuals.
:::

# Plural predicates

:::definition "pa_star" (lean := "supClosure, Mereology.properPlural")
Link's $`{*}P` is the set of all sums of members of $`P`. The *proper plural* $`{\oplus}P` contains the members of $`{*}P` that are not atoms.
:::

:::theorem "pa_star_sets" (lean := "Finset.mem_supClosure_image_singleton, Mereology.mem_supClosure_iff_of_forall_isAtom")
*Members of the closure.* For a set $`P` of atoms, $`{*}P` holds of the individuals other than the null one all of whose atoms are in $`P`, provided that the individual has finitely many atoms. If _boy_ holds of Al and Bo, _boys_ on this meaning holds of Al, of Bo and of their sum.
:::

:::theorem "pa_cumulative_relations" (lean := "Finset.mem_supClosure_image_prodMap_singleton")
*Cumulative relations.* For a relation $`R` between individuals, $`{**}R` is its closure under sums in both arguments. It holds of two finite nonempty pluralities $`X` and $`Y` if and only if every member of $`X` is related to some member of $`Y` and every member of $`Y` has some member of $`X` related to it.
:::

This is the cumulative reading of sentences such as _three boys saw five girls_.

# Cumulative and quantised reference

:::definition "pa_reference" (lean := "Mereology.CUM, Mereology.DIV, Mereology.QUA")
A predicate is

* *cumulative* if it holds of the sum of any two individuals it holds of, as do _water_ and _boys_;
* *divisive* if it holds of every part of an individual it holds of;
* *quantised* if it holds of no proper part of an individual it holds of, as does _two boys_.
:::

{definitions Linglib.Semantics.Mereology.Basic "CUM, DIV, QUA"}

:::theorem "pa_cum_qua" (lean := "Mereology.qua_and_cum_iff_subsingleton, Mereology.cum_properPlural")
*Cumulative and quantised predicates.* A predicate is both if and only if it holds of at most one individual. Proper plurals are cumulative.
:::

:::definition "pa_roles" (lean := "Mereology.SUM, Mereology.UP, Mereology.ME, Mereology.MO")
Let $`\theta` be a relation between objects and events, such as that between what is eaten and the eating.

* *Summativity*: if $`\theta(x, e)` and $`\theta(x', e')`, then $`\theta(x \sqcup x', e \sqcup e')`.
* *Uniqueness of participants*: an event has at most one $`\theta`-participant.
* *Mapping to events*: if $`\theta(x, e)`, every part of $`x` is related to some part of $`e`.
* *Mapping to objects*: if $`\theta(x, e)`, every part of $`e` is related to some part of $`x`.
:::

{definitions Linglib.Semantics.Mereology.Relation "SUM, UP, ME, MO"}

:::theorem "pa_transfer" (lean := "Krifka1989.cum_inter_vp, Krifka1989.qua_vp_of_not_iter, Krifka1989.not_qua_vp_readTwice, Krifka1998.eat_apples_cum, Krifka1998.eat_two_apples_qua")
*Transfer from object to verb phrase.* The results are Krifka's.

* If the verb, its object and $`\theta` are cumulative, so is the verb phrase. _Eat apples_ is an example.
* If the object is quantised, and $`\theta` has unique participants and mapping to objects, the verb phrase is quantised, provided that no event affects a part of the object twice. _Eat two apples_ is an example.
* The proviso is needed. Reading a letter twice has a proper part that is a reading of the letter.
:::

# Points of variation

## Distributivity

:::definition "pa_d" (lean := "Mereology.D, Mereology.stratified")
Link's operator $`\mathrm{D}` applies to a predicate $`P`. $`\mathrm{D}(P)(x)` holds if $`P` holds of every atomic part of $`x`.

Champollion's *stratified reference* has two parameters, a dimension $`d` and a granularity $`g`. An individual $`x` is stratified by $`P` if it is a sum of members of $`P` whose values on $`d` are in $`g`.
:::

{definitions Linglib.Semantics.Plurality.Algebra "D"}
{definitions Linglib.Semantics.Mereology.Stratified "stratified"}

:::theorem "pa_distributivity" (lean := "Mereology.D_of_mem_stratified, Champollion2017.exists_theme_eq_of_theme_eq_sup, Champollion2017.not_exists_agent_eq_jordan")
*Relation between the two.* If the dimension is identity and the granularity is the set of atoms, stratification by $`P` entails $`\mathrm{D}(P)`, in domains in which sum is distributive.

With thematic roles as dimensions, a verb can be distributive on one role and not on another. If _kill_ is distributive on its theme, then _the officers killed Bonnie and Clyde_ entails that Bonnie was killed. There is a model in which this is so and no event of killing has one of the officers, Sheriff Jordan, as its agent.
:::

## Groups

:::definition "pa_group_def" (lean := "Plurality.GroupStructure, Plurality.GroupStructure.down_up, Plurality.GroupStructure.up_mem_groups")
In Landman's theory the atoms are divided into individuals and *groups*. Group formation $`{\uparrow}` maps a sum of two or more individuals to a group, which is an atom. Membership specification $`{\downarrow}` maps the group back to the sum: $`{\downarrow}{\uparrow}x = x`.
:::

:::theorem "pa_groups" (lean := "Plurality.GroupStructure.finsetModel, Plurality.infinite_of_injective_isMin")
*Groups and finite domains.* Landman's definition of 2000 forms groups from sums of individuals only, and has models in which finitely many individuals give finitely many groups. His definition of 1989 applies group formation to every element, groups included. Every domain of that kind with at least two elements is infinite.
:::

On theories without groups, such as Schwarzschild's, collective predicates apply to sums directly.

## Reciprocals

From Beck 2001:

{examples Beck2001 "ex99" (readings := true)}

{examples Beck2001 "ex135_141"}

:::definition "pa_reciprocal_readings" (lean := "Reciprocal.StrongReciprocity, Reciprocal.IntermediateReciprocity, Reciprocal.WeakReciprocity, Reciprocal.OneWayWeakReciprocity, Reciprocal.InclusiveAlternativeOrdering")
Readings of _the X R each other_, for a set $`X` with at least two members:

* *Strong Reciprocity*: any two distinct members are related by $`R`;
* *Intermediate Reciprocity*: any two distinct members are connected by a chain of $`R`-steps in $`X`;
* *Weak Reciprocity*: every member is related to another member, and another member is related to it;
* *One-way Weak Reciprocity*: every member is related to another member;
* *Inclusive Alternative Ordering*: for every member there is another to which it is related in one direction or the other.
:::

:::theorem "pa_reciprocal_order" (lean := "Reciprocal.recip_antitone, Reciprocal.StrongReciprocity.intermediate, Reciprocal.IntermediateReciprocity.oneWayWeak, Reciprocal.OneWayWeakReciprocity.inclusiveAlternativeOrdering")
*Reciprocal as a quantifier.* In the theory of Dalrymple and others _each other_ is one quantifier with two parameters, the way in which $`R` has to cover $`X` and whether its direction counts. The settings are ordered by strength, and a stronger setting entails a weaker one. In the list above, Strong Reciprocity entails Intermediate Reciprocity, which entails One-way Weak Reciprocity, which entails Inclusive Alternative Ordering.
:::

:::theorem "pa_cumulation_reciprocal" (lean := "Sternefeld1998.wr_map_iff, Sternefeld1998.sr_iff, Sternefeld1998.wr_of_weakReciprocity, Sternefeld1998.not_weakReciprocity_langendoenModel")
*Reciprocals from cumulation.* In Sternefeld's theory the readings come from the placement of $`{*}` and $`{**}`. The operator $`{**}` applied to _$`x` R $`y` and $`x \neq y`_ gives Weak Reciprocity, and two uses of $`{*}` give Strong Reciprocity.

This holds for relations between individuals. For relations between pluralities the form with $`{**}` is weaker than Weak Reciprocity: it is true in a model in which $`a` and $`b` are only jointly related to $`c`.
:::

## Plural number

:::definition "pa_number" (lean := "Number.inclusive, Number.exclusive")
On the *inclusive* meaning an existential sentence with a plural noun is true if there is at least one witness. On the *exclusive* meaning it is true if the number of witnesses is one for which the language uses the plural, which is more than one in a language with a singular and a plural.
:::

:::theorem "pa_multiplicity" (lean := "Number.exhIE_inclusive")
*Multiplicity as an implicature.* If the literal meaning is inclusive and the alternatives are the exclusive meanings of the other number values, exhaustification gives the exclusive meaning of the plural. In a language with a dual this is more than two.
:::

On the other kind of account the exclusive meaning is the literal one.

## Homogeneity

From Bar-Lev 2021:

{examples BarLev2021 "1a, 1b" (readings := true)}

:::theorem "pa_homogeneity" (lean := "Plurality.readings, Plurality.sInter_readings, Plurality.sUnion_readings, Plurality.barePlural_eq_true_iff, Plurality.barePlural_eq_false_iff, Plurality.gapExt_allPlural")
*Candidate readings and truth-value gaps.* In the theory of Križ and Spector a sentence with a plural has many readings, in each of which the predicate holds of some part of the plurality that is close enough to the whole. All readings are true if and only if the predicate holds of the whole plurality, and some reading is true if and only if it holds of some part.

For a distributive predicate this agrees with the trivalent meaning of Križ: true if all readings are true, false if none is, and otherwise without a truth value. His _all_ removes the gap.
:::

For the comparison of five theories see {ref "topic-plurals"}[Plural definites and homogeneity].

# Related topics not covered

* The mass and count distinction, for which Linglib has several accounts and no shared definition.
* Measure phrases and extensive measures.
* Kinds and bare plurals.
* Numerals and the interaction of cumulative readings with modified numerals.
* Covers, and distributivity to parts larger than atoms.
* Dependent plurals, and plural anaphora with plural information states ({bpref "dy_plural"}[]).

# References

{references "bar-lev-2021, beck-2001, beck-sauerland-2000, champollion-2017, champollion-krifka-2016, dalrymple-et-al-1998, hovda-2009, kriz-2016, kriz-spector-2021, krifka-1986, krifka-1989, krifka-1998, landman-1989, landman-2000, langendoen-1978, link-1983, link-1987, schwarzschild-1996, spector-2007b, sternefeld-1998, zweig-2009"}
