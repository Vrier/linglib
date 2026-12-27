module

public import VersoManual
public import VersoBlueprint
public import Studies.Barker2002
public import Studies.Barker2027
public import Studies.Hackl2009
public import Studies.KeenanStavi1986
public import Linglib.Semantics.Quantifier.Global
public import Linglib.Semantics.Quantifier.Polyadic
public import Linglib.Semantics.Quantifier.Square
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

#doc (Manual) "Quantification and scope" =>
%%%
tag := "area-quantification"
file := "Quantification"
htmlSplit := .never
%%%

_Every student_, _most students_ and _no student_ do not name anyone. They say something about which individuals have a property. This page collects the definitions that theories of such phrases share, the main results about them, and the points where theories have to choose.

*What is shared.* A determiner relates two sets, a restrictor and a scope. Conservativity, indifference to who the individuals are, and monotonicity are properties of such relations. When two quantifiers meet, one is evaluated inside the other.

*Where theories choose.* The two readings of _someone saw everyone_ are the same on every account here. How a sentence comes to have both is disputed ({bpref "q_raising"}[], {bpref "q_continuations"}[]), and so is what keeps a quantifier inside its clause ({bpref "q_islands"}[]). _Most_ may be a determiner of its own or a superlative ({bpref "q_superlative"}[]).

*How to read this page.* The definitions are Linglib's, and the theories are its formalizations of the papers, not written by the papers' authors. Each definition and result is stated in ordinary notation, and the panel under it holds the Lean it stands for. Lean has checked the proof of every result, but not that the wording and formulas here say the same as the Lean. The page was written from the Lean files and has not been checked against the papers.

# Quantifiers and determiners

$`E` is the set of individuals, and $`A, B` are subsets of it.

:::definition "q_types" (lean := "Quantifier, Quantifier.Det")
A *generalized quantifier* is a property of sets of individuals, the meaning of a noun phrase. A *determiner* $`D` takes a set $`A`, the *restrictor*, and gives a quantifier. $`D(A)(B)` says that the quantifier holds of $`B`, the *scope*. In _every student smokes_, $`A` is the set of students and $`B` the set of smokers.
:::

{definitions Linglib.Semantics.Quantifier.Defs "Quantifier, Det"}

:::definition "q_determiners" (lean := "Quantifier.Det.every, Quantifier.Det.some, Quantifier.Det.no, Quantifier.Det.the")
$$`\begin{aligned}
\lex{every}(A)(B) &\iff A \subseteq B \\
\lex{some}(A)(B) &\iff A \cap B \neq \emptyset \\
\lex{no}(A)(B) &\iff A \cap B = \emptyset \\
\lex{the}(A)(B) &\iff A \text{ has exactly one member, and it is in } B
\end{aligned}`

This _the_ is Russell's. For the alternative see {ref "topic-definites"}[Definite descriptions].
:::

{definitions Linglib.Semantics.Quantifier.Basic "every, some, no, the"}

:::theorem "q_counting" (lean := "Quantifier.Det.most_apply, Quantifier.Det.few_apply, Quantifier.Det.atLeast_apply, Quantifier.Det.exactly_apply")
*Determiners that count.*

$$`\begin{aligned}
\lex{most}(A)(B) &\iff |A \cap B| > |A \setminus B| \\
\lex{few}(A)(B) &\iff |A \cap B| < |A \setminus B| \\
\lex{at least n}(A)(B) &\iff |A \cap B| \geq n \\
\lex{exactly n}(A)(B) &\iff |A \cap B| = n
\end{aligned}`

_Few_ here means fewer than half. The sizes are meant for finite sets.
:::

:::theorem "q_duality" (lean := "Quantifier.Det.compl_some, Quantifier.Det.innerNeg_every, Quantifier.Det.dual_every, Quantifier.Det.squareRelations_square")
*Negation.* _No_ is the negation of _some_, and it is _every_ with its scope negated. _Some_ is the dual of _every_: _some student smokes_ says that not every student fails to smoke.

_Every_, _no_, _some_ and _not every_ form the classical square of opposition if and only if the restrictor is not empty. If there are no students, _every student smokes_ and _no student smokes_ are both true.
:::

# Properties of determiners

## Conservativity

:::definition "q_conservative" (lean := "Quantifier.Det.Conservative, Quantifier.Det.Intersective, Quantifier.Det.CoIntersective")
A determiner is *conservative* if only the part of the scope inside the restrictor matters.

$$`D(A)(B) \iff D(A)(A \cap B)`

It is *intersective* if it depends on $`A \cap B` alone, and *co-intersective* if it depends on $`A \setminus B` alone.
:::

{definitions Linglib.Semantics.Quantifier.Defs "Conservative, Intersective, CoIntersective"}

_Every student smokes_ says the same as _every student is a student who smokes_. That every determiner of every language is conservative is an empirical claim, and not a theorem. The next two results say how much it excludes.

:::theorem "q_closure" (lean := "KeenanStavi1986.generateCompleteBoolean_generators_iff")
*Keenan and Stavi's theorem.* Take for each individual $`a` two simple determiners: $`a \in A \cap B`, and $`a \in A \to a \in B`. What can be built from these with negation and with conjunctions and disjunctions of any size is exactly the conservative determiners.
:::

:::theorem "q_number" (lean := "KeenanStavi1986.card_gq, KeenanStavi1986.card_consDet, Quantifier.Det.card_conservative_and_quantityInvariant")
*How many there are.* With $`n` individuals there are $`2^{4^n}` relations between sets. Of these $`2^{3^n}` are conservative, and $`2^{(n+1)(n+2)/2}` are conservative and also do not distinguish between individuals. For two individuals that is 65,536, then 512, then 64.
:::

:::theorem "q_symmetric" (lean := "Quantifier.Det.Conservative.symm_iff_intersective")
A conservative determiner is symmetric, so that $`D(A)(B)` and $`D(B)(A)` say the same, if and only if it is intersective.
:::

## Only the numbers matter

So far $`E` was fixed. A determiner such as _every_ has a meaning for whatever individuals there are, so for these definitions $`D` gives a relation $`D_E` for each finite domain $`E`.

:::definition "q_global" (lean := "Quantifier.Det.Family.Isom, Quantifier.Det.Family.Ext")
*Isomorphism closure.* Replacing the individuals one for one by others makes no difference, so it does not matter who they are.

*Extension.* Adding individuals that are in neither $`A` nor $`B` makes no difference.
:::

{definitions Linglib.Semantics.Quantifier.Global "Isom, Ext"}

:::theorem "q_numbers" (lean := "Quantifier.Det.Family.constant_iff, Quantifier.Det.Family.conservative_and_constant_iff_forall_ncard_eq")
A determiner is conservative, closed under isomorphism and satisfies extension if and only if $`D_E(A)(B)` depends on nothing but the two numbers $`|A \setminus B|` and $`|A \cap B|`.
:::

## Monotonicity

:::definition "q_monotone" (lean := "Quantifier.Det.ScopeMonotone, Quantifier.Det.ScopeAntitone, Quantifier.Det.RestrictorMonotone, Quantifier.Det.RestrictorAntitone")
A determiner is *upward monotone* in an argument if enlarging that argument preserves truth, and *downward monotone* if shrinking it does.
:::

{definitions Linglib.Semantics.Quantifier.Defs "ScopeMonotone, ScopeAntitone, RestrictorMonotone, RestrictorAntitone"}

_No student smokes_ entails _no student smokes cigars_, so _no_ is downward monotone in its scope.

::::theorem "q_table" (lean := "Quantifier.Det.conservative_every, Quantifier.Det.scopeMonotone_every, Quantifier.Det.restrictorAntitone_every, Quantifier.Det.coIntersective_every, KeenanStavi1986.not_intersective_every, Quantifier.Det.conservative_some, Quantifier.Det.scopeMonotone_some, Quantifier.Det.restrictorMonotone_some, Quantifier.Det.intersective_some, Quantifier.Det.conservative_no, Quantifier.Det.scopeAntitone_no, Quantifier.Det.restrictorAntitone_no, Quantifier.Det.intersective_no, Quantifier.Det.conservative_atLeast, Quantifier.Det.scopeMonotone_atLeast, Quantifier.Det.restrictorMonotone_atLeast, KeenanStavi1986.intersective_atLeast, Quantifier.Det.conservative_most, Quantifier.Det.scopeMonotone_most, Quantifier.Det.not_restrictorMonotone_most, Quantifier.Det.not_restrictorAntitone_most, Quantifier.Det.not_intersective_most")
*Five determiners compared.* All five are conservative.

:::table +header
* * Determiner
  * In the restrictor
  * In the scope
  * Intersective?
* * _every_
  * downward
  * upward
  * no, co-intersective
* * _some_
  * upward
  * upward
  * yes
* * _no_
  * downward
  * downward
  * yes
* * _at least n_
  * upward
  * upward
  * yes
* * _most_
  * neither
  * upward
  * no
:::

_Every_ fails to be intersective as long as there is an individual. For _at least n_ and _most_ the monotonicities are proved for finite domains. What _most_ lacks is shown on domains of two and three individuals.
::::

:::theorem "q_universals" (lean := "Quantifier.Det.satisfiesUniversals_iff, Quantifier.Det.satisfiesUniversals_exactly")
*Barwise and Cooper's universals.* They propose that a simple determiner is conservative, and that its noun phrases are monotone or conjunctions of monotone ones. This holds if and only if the determiner is conservative and its scopes have no gaps: if $`D(A)` holds of $`B_1` and of $`B_2`, it holds of every set between them. _Exactly n_ passes, as the conjunction of _at least n_ and _at most n_.
:::

:::theorem "q_single_out" (lean := "Quantifier.Det.Conservative.iff_subset, Quantifier.Det.Conservative.iff_inter_nonempty, Quantifier.Det.Conservative.iff_disjoint")
*What singles them out.* These are results of van Benthem's.

* _Every_ is the only conservative determiner that is reflexive and antisymmetric.
* _Some_ is the only one that does not distinguish between individuals, is symmetric, has $`D(A)(A)` whenever it has $`D(A)(B)`, and holds of some single individual, as $`D(\{x\})(\{x\})`, but not of every set in this way.
* _No_ is the only one that does not distinguish between individuals, is symmetric, has $`D(A)(B)` for every $`B` whenever it has $`D(A)(A)`, and fails of some single individual but not of every set.
:::

# Scope

:::definition "q_iterate" (lean := "Quantifier.Polyadic.iterate")
$`D_1` with restrictor $`A` *takes scope over* $`D_2` with restrictor $`B`, for a relation $`R`, in

$$`D_1(A)(\{x \mid D_2(B)(\{y \mid R(x, y)\})\}).`

The other scope order exchanges the two determiners, with the arguments of $`R` exchanged too.
:::

{definitions Linglib.Semantics.Quantifier.Polyadic "acc, iterate"}

:::theorem "q_entailment" (lean := "Quantifier.Polyadic.iterate_every_some_of_some_every")
If some member of $`A` is related to every member of $`B`, then every member of $`B` has some member of $`A` related to it. So the reading of _someone saw everyone_ on which _someone_ takes wide scope entails the other.
:::

:::theorem "q_resumption" (lean := "Quantifier.Polyadic.resume_no_iff, Quantifier.Polyadic.iterate_no_no_iff")
*Not every combination is one quantifier inside another.* Two negative quantifiers can count pairs instead, as one quantifier over pairs. For _no_ and _no_:

* counting pairs, no $`A` is related to any $`B`, as in the negative concord reading of _no one loves no one_;
* one inside the other, every $`A` is related to some $`B`, the double negation reading.
:::

{definitions Linglib.Semantics.Quantifier.Polyadic "resume"}

# Where theories choose

## How a sentence gets two scope orders

An example from Barker 2002, where a > b says that _a_ takes scope over _b_:

{examples Barker2002 "17c" (readings := true)}

:::theorem "q_raising" (lean := "Barker2027.uninterpretable_amySawEveryone, Barker2027.meanings_amySawEveryone, Barker2027.meanings_linear_inverse")
*Movement.* Quantifier Raising moves a noun phrase to the edge of the sentence and leaves a trace, which a binder abstracts over.

With function application and abstraction as the only rules, _Amy saw everyone_ has no meaning as it is pronounced, because _saw_ needs an individual as its object. With _everyone_ raised it says that everyone is in the set of those Amy saw.

In _someone saw everyone_ both raise, and the one raised last takes wide scope.

$$`\begin{aligned}
\lex{someone} \text{ last} &: \lex{some}(P)(\{y \mid \lex{every}(P)(\{x \mid y \text{ saw } x\})\}) \\
\lex{everyone} \text{ last} &: \lex{every}(P)(\{x \mid \lex{some}(P)(\{y \mid y \text{ saw } x\})\})
\end{aligned}`

$`P` is the set of people.
:::

:::theorem "q_continuations" (lean := "Barker2002.every_man_saw_a_woman_surface, Barker2002.every_man_saw_a_woman_inverse")
*Continuations.* Nothing moves. Every expression takes the rest of the sentence as an argument, and a quantifier says something about that. A rule that combines two expressions can evaluate either one first, and the first takes wide scope.

_Every man saw a woman_ means that for every man there is a woman he saw if the subject comes first, and that there is a woman whom every man saw if the verb phrase does.
:::

:::theorem "q_shifting" (lean := "Barker2027.meanings_argumentRaising")
*Type shifting.* Instead of the quantifier moving, the verb can change its type to take quantifiers as arguments. For _saw_, with an object $`Q` and a subject $`P`, one shifted meaning is $`Q(\{x \mid P(\{y \mid y \text{ saw } x\})\})`, with the object taking wide scope. This meaning can also be derived by raising, if a rule that lifts the type of an expression is added.
:::

These accounts agree on the sentences above. What might tell them apart is which orders they leave out.

:::theorem "q_integrity" (lean := "Barker2002.no_split_scoping, Barker2002.ex43a, Barker2002.ex43b, Barker2002.ex43c, Barker2002.ex43d")
*With continuations the quantifiers inside one noun phrase stay together.* For _someone saw a friend of everyone_ the grammar derives four of the six orders. It does not derive the two in which _someone_ comes between _a_ and _everyone_.
:::

The judgments in Barker 2002 are the same four:

{examples Barker2002 "43" (readings := true)}

Linglib does not work out which of the six orders Quantifier Raising gives for this sentence, so this page cannot say whether the example decides between the two.

## What stops a quantifier

From Barker 2027:

{examples Barker2027 "18a, 18b, 20b" (readings := true)}

∃ is the subject and ∀ is _everyone_ or _each speaker_.

:::theorem "q_command" (lean := "PhraseStructure.Tree.canScopeOver_islandFor_iff, PhraseStructure.Tree.canScopeOver_bot")
*Raising with islands.* Suppose that some phrases are islands, which certain quantifiers cannot raise out of. Then one phrase can take scope over another, in any number of steps, if and only if every phrase around the first that is an island for it is also around the second. Without islands, of two phrases with neither inside the other, each can take scope over the other.

The first statement assumes that islands are given by the category of a phrase and the words of the quantifier, that neither phrase is inside the other, that the words of the first phrase and some word of the second occur once in the sentence, and that nothing is adjoined to the first phrase.
:::

:::theorem "q_islands" (lean := "Barker2027.not_fits_ofReadings, Barker2027.rows_everyIsland")
*Every is not each.* No theory of islands fits both (18b) and (20b) if all it can see of a quantifier is its meaning, because Linglib gives _every_ and _each_ the same meaning. The theory on which a tensed clause is an island for _every_ and not for _each_ fits all three examples above.
:::

## Whether _most_ has parts

:::theorem "q_superlative" (lean := "Hackl2009.exists_superlative_rivals_iff, Hackl2009.exists_superlative_rivals_nonempty_iff, Hackl2009.exists_superlative_pluralities_iff")
*Hackl: most is the superlative of many.* _John climbed most mountains_ then says that he climbed some group of mountains that is larger than every rival group. For a finite restrictor:

* if the rivals are the groups that share no mountain with it, this is _most_ as defined in {uses "q_counting"}[];
* if it is also presupposed that there is a rival, there must be at least three mountains as well;
* if the rivals are all the other groups, it says that there are mountains and he climbed all of them.
:::

From Hackl 2009:

{examples Hackl2009 "43"}

The presupposition is what makes the superlative differ from the plain determiner here. With just two mountains the superlative sentence cannot be true ({bpref "q_superlative"}[]).

# Not on this page

* Indefinites that take scope out of islands, and the choice functions and discourse referents proposed for them.
* Whether _every_ presupposes that its restrictor is not empty. In the definition used here it does not ({bpref "q_duality"}[]).
* Cooper storage and Combinatory Categorial Grammar, as further accounts of scope.
* Cumulative and branching readings of two quantifiers.
* Generics and adverbs of quantification such as _always_.
* Scalar implicatures of _some_, and what licenses _any_.

# References

{references "barker-2002, barker-2027, barwise-cooper-1981, hackl-2009, heim-kratzer-1998, keenan-stavi-1986, may-1985, peters-westerstahl-2006, van-benthem-1984"}
