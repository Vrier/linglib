module

public import VersoManual
public import VersoBlueprint
public import Linglib.Semantics.Dynamic.DomainSemantics
public import Linglib.Semantics.Dynamic.RegisterStructure.Basic
public import Linglib.Semantics.Dynamic.State.OfFile
public import Linglib.Semantics.Dynamic.Update.Antidomain
public import Linglib.Semantics.Dynamic.Update.Consequence
public import Linglib.Semantics.Dynamic.Update.Trivalent
public import Studies.Brasoveanu2010
public import Studies.Chatain2025
public import Studies.Elliott2023
public import Studies.Hofmann2025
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

#doc (Manual) "Dynamic meaning" =>
%%%
tag := "area-dynamic"
file := "DynamicMeaning"
htmlSplit := .never
%%%

Definitions shared by theories on which the meaning of a sentence is the change it makes to a body of information, the main results about them, and the points on which the theories differ. The central data are pronouns whose antecedent is an indefinite in another sentence or clause, as in _a dog came in; it lay down_ and _if a man owns a donkey, he beats it_.

The accounts below differ on negation and the antecedents it makes available ({bpref "dy_table"}[]), on weak and strong readings of donkey sentences ({bpref "dy_donkey_readings"}[]), on whether a state is a single assignment or a set of them ({bpref "dy_plural"}[]), and on the place of epistemic modals ({bpref "dy_might"}[]).

The definitions are Linglib's, and the theories are its formalisations of the papers, made without the papers' authors. The panel under each definition or result contains the corresponding Lean. Lean has checked the proof of every result. The match between the Lean and the wording and formulas on this page is unchecked, as is the match between the page and the papers.

# Information states

:::definition "dy_state" (lean := "DynamicSemantics.Possibility, DynamicSemantics.State, DynamicSemantics.State.Familiar, DynamicSemantics.State.Novel")
A *possibility* is a pair $`(w, g)` of a world and an assignment of individuals to variables. In the states below $`g` may be partial. An *information state* is a set of possibilities.

A variable is *familiar* in a state if every possibility in it gives the variable a value, and *novel* if none does.
:::

{definitions Linglib.Semantics.Dynamic.State.Basic "State, Familiar, Novel"}

:::definition "dy_file" (lean := "DynamicSemantics.File, DynamicSemantics.File.worlds")
A *file*, in Heim's sense, has a set of cards $`X` and a set of satisfying possibilities, here with total assignments. Two possibilities that agree on the cards are either both in the satisfaction set or both outside it. A file is true in a world if some assignment satisfies it there.
:::

:::theorem "dy_file_state" (lean := "DynamicSemantics.File.equivSigmaUniformAt, DynamicSemantics.File.toState_inf")
*Files as information states.* If there is at least one individual, the files correspond one to one to pairs of a set of variables $`X` and an information state whose possibilities all give values to exactly the variables in $`X`. The information of two files together is the merge of their states.
:::

# Dynamic meanings

:::definition "dy_update" (lean := "DynamicSemantics.Update, DynamicSemantics.Update.test, DynamicSemantics.Update.IsTest")
Let $`S` be a set of points, such as assignments or possibilities. An *update* is a relation $`D` between points. $`i \mathrel{D} j` says that $`j` is a possible output for the input $`i`. $`D` is true at $`i` if it has an output there.

An update is a *test* if it never changes its input. The test of a condition $`C` lets $`i` through if $`i` satisfies $`C`, and has no output otherwise.
:::

{definitions Linglib.Semantics.Dynamic.Update.Basic "Update, test, IsTest"}

:::definition "dy_ccp" (lean := "DynamicSemantics.ContextChange, DynamicSemantics.ContextChange.IsDistributive, DynamicSemantics.ContextChange.IsClassical")
A *context change potential* is a function $`\varphi` from sets of points to sets of points. The result of updating $`s` with $`\varphi` is written $`s[\varphi]`.

It is *distributive* if $`s[\varphi]` is the union of $`\{i\}[\varphi]` for the points $`i` in $`s`, and *eliminative* if $`s[\varphi] \subseteq s`.
:::

{definitions Linglib.Semantics.Dynamic.Update.ContextChange "ContextChange, IsDistributive, IsClassical"}

:::theorem "dy_relations" (lean := "DynamicSemantics.Update.lower_image, DynamicSemantics.ContextChange.image_lower, DynamicSemantics.Update.image_isDistributive")
*Relations and distributive functions.* An update $`D` gives a context change potential, which takes $`s` to all outputs for inputs in $`s`. The potentials obtained in this way are exactly the distributive ones, and each comes from exactly one update.
:::

:::theorem "dy_classical" (lean := "DynamicSemantics.ContextChange.isClassical_iff_up_down_eq, DynamicSemantics.ContextChange.exists_eq_image_test_iff")
*Static meanings.* A context change potential is distributive and eliminative if and only if it intersects its input with a fixed set of points. These are the potentials that come from tests.
:::

# Connectives

:::theorem "dy_connectives" (lean := "DynamicSemantics.Update.antidomain_def, DynamicSemantics.Update.dimp_eq, DynamicSemantics.Update.dor_eq")
*Connectives on updates.* Conjunction is composition: $`D_1 ; D_2` updates with $`D_1` and then with $`D_2`. The other connectives are those of Dynamic Predicate Logic.

$$`\begin{aligned}
\neg D &\text{ is the test that } D \text{ has no output} \\
D_1 \Rightarrow D_2 &\text{ is the test that } D_2 \text{ has an output at every output of } D_1 \\
D_1 \vee D_2 &\text{ is the test that } D_1 \text{ or } D_2 \text{ has an output}
\end{aligned}`
:::

:::theorem "dy_interdefinable" (lean := "AntidomainMonoid.dor_eq_dimp, AntidomainMonoid.dimp_dimp")
*Conditionals.* $`D_1 \vee D_2` is $`\neg D_1 \Rightarrow D_2`. $`D_1 \Rightarrow (D_2 \Rightarrow D_3)` is $`(D_1 ; D_2) \Rightarrow D_3`.
:::

# Indefinites and pronouns

:::definition "dy_random" (lean := "DynamicSemantics.Update.randomAssign, DynamicSemantics.State.randomAssign")
*Random assignment* $`[x]` gives $`x` an arbitrary value: $`i \mathrel{[x]} j` if and only if $`j` is $`i[x \mapsto e]` for some individual $`e`. On information states it replaces each possibility by all those that differ from it at most in the value of $`x`.
:::

{definitions Linglib.Semantics.Dynamic.RegisterStructure.Basic "randomAssign"}

An indefinite contributes a random assignment, and a pronoun the value of its variable. _A dog came in_ is $`[x] ; \text{dog}(x) ; \text{came-in}(x)`.

:::theorem "dy_egli" (lean := "DynamicSemantics.Update.mem_randomAssign_comp, DynamicSemantics.State.familiar_randomAssign")
*Scope extension.* $`[x] ; D` has the output $`j` at $`i` if and only if $`D` has the output $`j` at $`i[x \mapsto e]` for some $`e`. Composition is associative, so an indefinite binds pronouns in everything that follows it. After $`[x]`, the variable $`x` is familiar.
:::

:::theorem "dy_donkey" (lean := "AntidomainMonoid.dimp_dimp, DynamicSemantics.Update.dimp_eq, DynamicSemantics.Update.mem_core_randomAssign")
*Indefinites in antecedents.* $`([x] ; D_1) \Rightarrow D_2` is $`[x] \Rightarrow (D_1 \Rightarrow D_2)`, which lets $`i` through if and only if $`D_1 \Rightarrow D_2` has an output at $`i[x \mapsto e]` for every $`e`.
:::

The indefinites of _if a man owns a donkey, he beats it_ therefore have universal force: every man beats every donkey he owns. From Heim 1982:

{examples Heim1982 "conditional_donkey, relative_donkey"}

:::theorem "dy_felicity" (lean := "DynamicSemantics.FileChange.admits_indefinite, DynamicSemantics.FileChange.admits_definite, DynamicSemantics.PartialUpdate.IsEliminative.not_admits_indefinite, DynamicSemantics.State.randomAssign_le")
*Novelty and familiarity.* In Heim's theory an indefinite with variable $`x` is defined on a file only if the file has no card for $`x`. A definite with variable $`x` is defined only if the file has a card for $`x` and entails the descriptive content. An eliminative sentence keeps all cards, so a variable already in use cannot be that of a later indefinite.

If $`x` is novel, random assignment only adds information, in the sense that every possibility of the new state extends one of the old.
:::

# Presupposition

:::definition "dy_partial" (lean := "DynamicSemantics.PartialUpdate, DynamicSemantics.PartialUpdate.Admits, DynamicSemantics.PartialUpdate.seq, DynamicSemantics.PartialUpdate.neg, DynamicSemantics.PartialUpdate.cond")
A *partial update* is a partial function from states to states. A state *admits* $`\varphi` if $`s[\varphi]` is defined. The presuppositions of a sentence are conditions on the states that admit it.

$$`\begin{aligned}
s[\varphi \wedge \psi] &= s[\varphi][\psi] \\
s[\neg\varphi] &= s \setminus s[\varphi] \\
s[\varphi \to \psi] &= s \setminus (s[\varphi] \setminus s[\varphi][\psi])
\end{aligned}`

Each is defined if and only if the parts on the right are.
:::

{definitions Linglib.Semantics.Dynamic.Update.Partial "PartialUpdate, Admits, seq, neg, cond"}

:::theorem "dy_projection" (lean := "DynamicSemantics.PartialUpdate.admits_seq, DynamicSemantics.PartialUpdate.cond_eq_neg_seq_neg")
*Presupposition projection.* $`s` admits $`\varphi \wedge \psi` if and only if $`s` admits $`\varphi` and $`s[\varphi]` admits $`\psi`. The conditional is $`\neg(\varphi \wedge \neg\psi)`, so its consequent is evaluated in the state updated with the antecedent.
:::

:::theorem "dy_kleene" (lean := "DynamicSemantics.ContextChange.Partial.admits_seq_ofTrivalent, DynamicSemantics.ContextChange.Partial.ofTrivalent_meetMiddle, DynamicSemantics.ContextChange.Partial.ofTrivalent_neg")
*Correspondence with trivalent logic.* A trivalent proposition gives a partial update on sets of worlds, defined where the proposition has a truth value at every world of the state. Under this correspondence Heim's conjunction is the Middle Kleene conjunction of Peters, and her negation is the trivalent negation.
:::

For the predictions of trivalent truth tables see {ref "topic-projection"}[Presupposition projection].

# Validity

:::definition "dy_validity" (lean := "DynamicSemantics.EntailsFrom, DynamicSemantics.Entails, DynamicSemantics.PreservesAcceptance")
A state *accepts* $`\varphi` if $`s[\varphi] = s`. Three notions of consequence, from Veltman:

* *validity₁*: updating the state of no information with the premises gives a state that accepts the conclusion;
* *validity₂*: updating any state with the premises gives a state that accepts the conclusion;
* *validity₃*: every state that accepts all the premises accepts the conclusion.
:::

{definitions Linglib.Semantics.Dynamic.Update.Consequence "EntailsFrom, Entails, PreservesAcceptance"}

:::theorem "dy_validities" (lean := "DynamicSemantics.Entails.preservesAcceptance, DynamicSemantics.tfae_entails, DynamicSemantics.ContextChange.isAdditive_iff_isClassical")
*Relations between the notions.* Validity₂ implies validity₃. If the premises and the conclusion are additive, which for sets of points means distributive and eliminative, all three are equivalent.
:::

# Points of variation

## Negation and double negation

From Hofmann 2025:

{examples Hofmann2025 "ex1a, ex1b, ex9"}

In these examples the negated indefinite provides no antecedent for the pronoun, and the doubly negated one does.

:::theorem "dy_neg_dpl" (lean := "DynamicSemantics.Update.antidomain_antidomain, DynamicSemantics.Update.isTest_iff_antidomain_antidomain")
*Dynamic Predicate Logic.* $`\neg\neg D` is the test that $`D` has an output. It is equal to $`D` if and only if $`D` is a test, so the double negation of an indefinite provides no antecedent.
:::

:::theorem "dy_neg_file" (lean := "DynamicSemantics.FileChange.neg_neg_apply, DynamicSemantics.FileChange.not_admits_definite_of_mem_neg, Elliott2023.not_admits_definite_neg_neg")
*File change.* Negation adds no card, so a later definite with the variable of a negated indefinite is undefined. For eliminative $`\varphi`, $`\neg\neg\varphi` is true in the same worlds as $`\varphi` and drops the cards that $`\varphi` adds.
:::

:::theorem "dy_neg_bilateral" (lean := "DynamicSemantics.BilateralUpdate.neg, DynamicSemantics.BilateralUpdate.exists_, DynamicSemantics.BilateralUpdate.neg_neg, DynamicSemantics.BilateralUpdate.egli, DynamicSemantics.BilateralUpdate.negative_exists_pred1, Elliott2023.familiar_positive_neg_neg_exists")
*Bilateral update.* In Elliott's theory a sentence has a positive and a negative update, and negation exchanges them, so $`\neg\neg\varphi` is $`\varphi`. The negative update of an existential assigns no value to its variable. If $`x` is novel and there is at least one individual, the negative update of $`\exists x\, P(x)` keeps the possibilities in whose world nothing is $`P`.
:::

:::theorem "dy_neg_flat" (lean := "DynamicSemantics.Intensional.DynamicProposition.not_not, DynamicSemantics.Intensional.DynamicProposition.dec_not_empty, Hofmann2025.not_isTest_not_dec, Hofmann2025.mem_dom_not_not_comp_predicate, Hofmann2025.mem_dom_not_comp_predicate_self")
*Flat update.* In Hofmann's theory a variable denotes an individual relative to a world, and an indefinite introduces its variable even under negation. Negation takes the complement of the set of worlds in which the clause holds. A pronoun refers only in worlds in which its antecedent has a referent.

After a negated indefinite, a pronoun asserted by the same speaker leaves no world compatible with the speaker's commitments. After a doubly negated one, _it is S_ is true in the worlds in which some $`R` is $`S`, where $`R` is the property in the indefinite.
:::

::::theorem "dy_table" (lean := "DynamicSemantics.Update.antidomain_antidomain, DynamicSemantics.FileChange.neg_neg_apply, DynamicSemantics.BilateralUpdate.neg_neg, DynamicSemantics.Intensional.DynamicProposition.not_not")
*Comparison of the four negations.*

:::table +header
* * Theory
  * Negation
  * Double negation
  * Antecedent after double negation
* * Dynamic Predicate Logic
  * test that there is no output
  * test that there is an output
  * no
* * File change
  * difference of files
  * $`\varphi` without its new cards
  * no
* * Bilateral update
  * exchange of positive and negative update
  * $`\varphi`
  * yes
* * Flat update
  * complement of the clause's worlds
  * $`\varphi` with its largest set of worlds
  * yes
:::
::::

*Unconfirmed readings of two papers.* [A draft set of tests](https://github.com/Vrier/linglib/pull/8) compares these negations with that of Abney and Keshet 2025 and finds two problems. Each depends on a reading of the paper that has not been confirmed.

* The bilateral negated existential has the wrong truth conditions if its variable already has a value. The results above assume a novel variable. Elliott's definition (20) does not state this condition, and may take it for granted.
* Abney and Keshet's negation is $`w \notin \Sigma w\varphi`. With $`w` ranging over all sets of worlds, every doubly negated sentence is false. With $`w` ranging over single worlds the problem disappears.

For negated indefinites in disjunctions see {ref "topic-bathroom"}[Bathroom disjunctions].

## Weak and strong readings of donkey sentences

From Kanazawa 1994:

{examples Kanazawa1994 "strong_dominant" (readings := true)}

On the strong reading every farmer beats every donkey he owns. On the weak reading every farmer who owns a donkey beats one he owns. The conditional of {bpref "dy_donkey"}[] gives the strong reading only.

:::theorem "dy_donkey_readings" (lean := "Chatain2025.forall_donkey_eq_true_iff, Chatain2025.exists_donkey_eq_true_iff, Chatain2025.supervaluationOn_donkey_eq_undefined_iff")
*Both readings from choice functions.* In Chatain's theory the pronoun denotes the individual that a choice function $`f` selects from the witnesses of the indefinite.

* The sentence is true for every $`f` if and only if the strong reading is true.
* It is true for some $`f` if and only if the weak reading is true.
* Taken as true if true for every $`f` and false if true for none, the sentence has no truth value exactly when the weak reading is true and the strong one is not.

The choice may vary from farmer to farmer, and there is assumed to be at least one individual.
:::

## Plural information states

From Brasoveanu 2010:

{examples Brasoveanu2010 "5, 6" (readings := true)}

:::definition "dy_plural_state" (lean := "DynamicSemantics.Plural.value, DynamicSemantics.Plural.dep")
In plural logics a point is a set $`I` of assignments. The value of $`u` in $`I` is the set of values that the members of $`I` give to $`u`. $`I` also records *dependencies*, the pairs of values that single members of $`I` give to two variables.
:::

{definitions Linglib.Semantics.Dynamic.Plural "value, dep"}

:::theorem "dy_plural" (lean := "Brasoveanu2010.courtAt₂_pretty_true_iff, Brasoveanu2010.courtAt₂_come₂_true_iff, Brasoveanu2010.courtAt₁_pretty_true_iff")
*Quantificational subordination.* Let _a woman_ take narrow scope, so that the women may differ from convention to convention, and let there be at least one convention.

* (5), with singular _she_, is true if and only if Harvey courts one and the same woman at every convention and she is very pretty. Wide scope gives the same truth conditions.
* (6), with _always_, can be true with different women. It is true if and only if at every convention Harvey courts some woman who comes to its banquet with him.

_Always_ uses the stored dependency between conventions and women.
:::

## Epistemic modals

:::definition "dy_modals" (lean := "DynamicSemantics.ContextChange.might, DynamicSemantics.ContextChange.must")
In Veltman's update semantics _might_ and _must_ are tests on the whole state.

$$`\begin{aligned}
s[\lex{might } \varphi] &= s \text{ if } s[\varphi] \neq \emptyset, \text{ and } \emptyset \text{ otherwise} \\
s[\lex{must } \varphi] &= s \text{ if } s[\varphi] = s, \text{ and } \emptyset \text{ otherwise}
\end{aligned}`
:::

:::theorem "dy_might" (lean := "DynamicSemantics.ContextChange.might_not_isDistributive, DomainSemantics.Sentence.update_might, DomainSemantics.Sentence.update_must, DomainSemantics.informationalConsequence_iff_preservesAcceptance")
*Non-distributivity of might.* _Might_ is not distributive in general, so by {uses "dy_relations"}[] no relation between points expresses it.

The same meaning has a static formulation, the domain semantics of Yalcin, in which truth is relative to a world and an information state. Updating with a sentence of domain semantics gives Veltman's _might_ and _must_, and its informational consequence is validity₃.
:::

For domain semantics see {ref "area-modality"}[Modality and conditionals].

# Related topics not covered

* Discourse representation structures, for which Linglib has no shared definition.
* Accounts of donkey pronouns as descriptions, such as those with situations, and their comparison with the accounts here.
* Adverbs of quantification and the proportion problem.
* Exceptional scope of indefinites, and the use of sets of alternatives to derive it.
* Accommodation.
* Modal subordination.

# References

{references "abney-keshet-2025, brasoveanu-2010, chatain-2025, elliott-2023, groenendijk-stokhof-1991, groenendijk-stokhof-veltman-1996, heim-1982, heim-1983, hofmann-2025, kamp-1981, kanazawa-1994, karttunen-1974-presupposition, muskens-1996, peters-1979, van-den-berg-1996, veltman-1996, yalcin-2007"}
