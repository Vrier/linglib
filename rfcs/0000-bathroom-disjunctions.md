- Feature Name: `bathroom_disjunction_comparison`
- Start Date: 2026-12-27
- RFC PR: not yet opened on linglib-community/linglib
- Linglib Issue: not yet opened

## Summary

Put four theories of anaphora that Linglib already formalizes on the same six scenarios, for one
sentence, and have Lean check a table of what each predicts:

> Either there's no bathroom, or it's upstairs.

This is a pilot.

## Motivation

The four studies each prove what their own theory says about this sentence, in their own terms.
Nothing sets the results side by side, so a reader cannot see that they disagree, or on which
judgement.

## Guide-level explanation

These are the predictions, proved in a [draft pull
request](https://github.com/Vrier/linglib/pull/2) from the models in the four studies (T is
true, F is false, and **#** is presupposition failure). The rows with two bathrooms hold for any
larger number too.

| Bathrooms | [Hofmann 2025](../Studies/Hofmann2025.lean) | [Elliott 2023](../Studies/Elliott2023.lean) | [Abney & Keshet 2025](../Studies/AbneyKeshet2025.lean) | [Chatain 2025](../Studies/Chatain2025.lean) |
|---|---|---|---|---|
| none | T | T | T | T |
| one, upstairs | T | T | T | T |
| one, elsewhere | F | F | F | F |
| two, both upstairs | T | T | **#** | T |
| two, one upstairs | **T** | **both T and F** | **#** | **neither** |
| two, none upstairs | F | F | **#** | F |

- **Two bathrooms, one upstairs** separates all four. The Elliott column is the bare update, on which
  the sentence can be both verified and falsified there. Asserted exhaustively, relative to the
  question of exactly which world we are in, the sentence and its negation are both ruled out, so this
  account then matches Chatain's in all six rows. Under a coarser question the sentence can survive.
  The two accounts therefore have to be told apart by varying the question, not the bathrooms.
- **Two bathrooms, both upstairs** isolates Abney and Keshet, whose pronoun presupposes a unique
  bathroom. It is the cleaner test, since the other three agree that the sentence is true.

The example data already bears on the mixed case. Elliott reports that *Either Gabe doesn't have a
credit card with him, or he paid with it* is true if he paid with one card and not another
(`elliott2023_10`), but that *Either Gabe doesn't have an umbrella, or he forgot to bring it* has
the reading that he forgot every umbrella (`elliott2023_11b`). A theory with one fixed reading needs
something further to cover both: no column fits the two sentences together, but Elliott's theory
does if the question under discussion changes with the sentence. Elliott and Sudo report the same
existential reading for a credit card sentence and reject the universal one (`elliottsudo2025_18`).
On uniqueness, the same paper cites *Either Sue didn't buy a sage plant, or she bought eight others along with
it* as acceptable (`elliottsudo2025_14`), which is a problem for a pronoun that presupposes a unique
plant.

## Reference-level explanation

1. **Scenarios.** The six rows above, given by which bathrooms there are and which are upstairs. They
   mention no theory, and every situation is in exactly one.
2. **Outcomes.** A shared type that keeps apart what the theories keep apart. Three truth values are
   not enough: Elliott needs *both*, and Chatain's *neither* (the choice of witness matters) is not
   Abney and Keshet's presupposition failure. The type is `Outcome`, in
   `Linglib/Semantics/Outcome.lean`: true, false, both, gap, or presupposition failure. If a theory
   that does not cover every scenario is added later, a sixth value, *no prediction*, would stop it
   being marked wrong for a case it does not address.
3. **Linking maps.** One `bathroomOutcome` in each study, from its own semantics to an `Outcome` at a
   world, as [CONTRIBUTING](../CONTRIBUTING.md) describes. Elliott has a second, for exhaustive
   assertion relative to a question.
4. **Table.** One file imports the four studies. The table is `Theory.predict`, and
   `outcome_eq_predict` derives every cell from the studies' models, for any worlds and individuals.
   `separates_mixed_iff` says which theories the mixed case separates.

No existing definition changes.

## Faithfulness to sources

- Lean proves every cell of the table, and that exhaustified Elliott and Chatain have the same
  outcome in every model (`outcome_elliottExh_eq_chatain`). The proofs are in the draft pull request
  above, which is not merged.
- Lean does not check that each `bathroomOutcome` is a fair reading of its paper. In particular,
  Hofmann's theory is given no presupposition failure: T means that a speaker can commit to such a
  world by asserting the sentence, and F that they can by denying it.
- The credit card, umbrella and sage plant sentences are treated as instances of the bathroom
  sentence. That is an assumption.
- Nobody has checked the four studies' treatment of this sentence against the papers. Elliott's
  has a record in `checks/`, with no sign-offs. The others have no record.
- No judgements for the two-bathroom scenarios have been collected for this RFC.

## Drawbacks

- **Upkeep.** The table breaks when any of the four studies is restructured. Keeping each linking map
  small limits this.
- **It can look like a scoreboard.** Each row tests a theory together with a logical form and
  assumptions about the question under discussion. The file should name those for each theory.

## Rationale and alternatives

- **Put it in the latest paper's study.** `Studies/README.md` asks for this when a study compares two
  papers, but three of these are from 2025 and none compares all four.
- **Do exhaustification first.** Its operators already share types, so it is easier, but it would not
  test whether theories with different notions of meaning can be compared.

## Prior art

The four theories are the main prior art, and the table above says what separates them. Not covered at first: the accounts in `mandelkern-2022` and
`spector-2026`, whose examples are in the data but which have no study file, and
`elliott-sudo-2025`. The reversed order, *Either it's upstairs, or there's no bathroom*, is also
left out, though it is likely to separate the theories again.

[Co-Linguistics](https://arxiv.org/abs/2609.37635) (Chemla, Spector, Kalomoiros and Schlenker) argues
for comparing formalized theories in Lean to find their crucial predictions, and uses bathroom
anaphora as an example of building a new theory. It does not compare these four.

## Unresolved questions

1. **Where should the table live?** Studies are limited to one paper, and `Generalizations/` may
   mention no framework. This RFC suggests a new top-level directory, `Comparisons/`, that may
   import studies and that no study may import. The pilot is being built there provisionally.
2. **Should the linking maps sit in the studies or beside the table?** The pilot puts them in the
   studies, where they are maintained with the theory. Beside the table they would leave the studies
   alone.
3. **Are these four the right theories, and is the mixed case described fairly for each?**

## Future possibilities

If the pilot works, the same pattern can serve other phenomena. Exhaustification is a natural second
case.
