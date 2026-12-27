# RFC: compare four theories of bathroom disjunctions

- **Status:** draft
- **Author:** Vrier
- **Area:** semantics
- **Discussion:** not yet opened

## Proposal

Put four theories of anaphora that Linglib already formalizes on the same six scenarios, for one
sentence, and have Lean check a table of what each predicts:

> Either there's no bathroom, or it's upstairs.

This is a pilot. If it works, the same pattern can serve other phenomena.

## Why

The four studies each prove what their own theory says about this sentence, in their own terms.
Nothing sets the results side by side, so a reader cannot see that they disagree, or on which
judgement. These are the predictions as read off the existing theorems (T true, F false, # presupposition
failure):

| Bathrooms | [Hofmann 2025](../Studies/Hofmann2025.lean) | [Elliott 2023](../Studies/Elliott2023.lean) | [Abney & Keshet 2025](../Studies/AbneyKeshet2025.lean) | [Chatain 2025](../Studies/Chatain2025.lean) |
|---|---|---|---|---|
| none | T | T | T | T |
| one, upstairs | T | T | T | T |
| one, elsewhere | F | F | F | F |
| two, both upstairs | T | T | **#** | T |
| two, one upstairs | **T** | **both T and F** | **#** | **neither** |
| two, none upstairs | F | F | **#** | F |

- **Two bathrooms, one upstairs** separates all four. The Elliott column is his bare update, on which
  the sentence can be both verified and falsified there. Asserted exhaustively, relative to the
  question of exactly which world we are in, the sentence and its negation are both ruled out, so his
  account then matches Chatain's in all six rows. Under a coarser question the sentence can survive.
  The two accounts therefore have to be told apart by varying the question, not the bathrooms.
- **Two bathrooms, both upstairs** isolates Abney and Keshet, whose pronoun presupposes a unique
  bathroom. It is the cleaner test, since the other three agree that the sentence is true.

The example data already bears on the mixed case. Elliott reports that *Either Gabe doesn't have a
credit card with him, or he paid with it* is true if he paid with one card and not another
(`elliott2023_10`), but that *Either Gabe doesn't have an umbrella, or he forgot to bring it* has the
reading that he forgot every umbrella (`elliott2023_11b`). A theory with one fixed reading needs
something further to cover both. Elliott and Sudo report the same existential reading for a credit
card sentence and reject the universal one (`elliottsudo2025_18`). On uniqueness, they cite *Either
Sue didn't buy a sage plant, or she bought eight others along with it* as acceptable
(`elliottsudo2025_14`), which is a problem for a pronoun that presupposes a unique plant.

## Design

1. **Scenarios.** The six rows above, as small finite models: which bathrooms there are and which
   are upstairs. They mention no theory.
2. **Outcomes.** A shared type that keeps apart what the theories keep apart. Three truth values are
   not enough: Elliott needs *both*, and Chatain's *neither* (the choice of witness matters) is not
   Abney and Keshet's presupposition failure. That makes five: true, false, both, gap and
   presupposition failure. If a theory without coverage is added later, a sixth value, *no prediction*, stops a theory being
   marked wrong for a case it does not address.
3. **Linking maps.** One per theory, and two for Elliott (the bare update, and exhaustive assertion
   relative to a question), from its own semantics to an outcome in each scenario, as
   [CONTRIBUTING](../CONTRIBUTING.md) describes. Each is proved from that study's existing theorems:
   `mem_dom_or_not_predicate` (Hofmann), `mem_world_negative_donkey` and `mem_positive_donkey` (Elliott's
   update), `world_exhAssert_bot` and `world_exhAssert_bot_neg` (his exhaustive assertion),
   `felicitous_bathroom143_iff` (Abney and Keshet), `supervaluationOn_joinMiddle` (Chatain).
4. **Table.** One file that imports the four and proves each cell, and that the mixed case
   separates every pair of the four columns above.

No existing definition changes.

## Rivals

The theories are the rivals. Not covered at first: the accounts in `mandelkern-2022` and
`spector-2026`, whose examples are in the data but which have no study file, and
`elliott-sudo-2025`. The reversed order, *Either it's upstairs, or there's no bathroom*, is also
left out, though it is likely to separate the theories again.

## Costs and alternatives

- **Upkeep.** The table breaks when any of the four studies is restructured. Keeping each linking map
  small limits this.
- **It can look like a scoreboard.** Each row tests a theory together with a logical form and
  assumptions about the question under discussion. The file should name those for each theory.
- **Put it in the latest paper's study.** `Studies/README.md` asks for this when a study compares two
  papers, but three of these are from 2025 and none compares all four.
- **Do exhaustification first.** Its operators already share types, so it is easier, but it would not
  test whether theories with different notions of meaning can be compared.

## What has been checked

- The table, and the match between Chatain and exhaustified Elliott, were read by hand off the theorem
  statements in the four studies. No Lean proves them yet.
- Abney and Keshet's study proves when the sentence is felicitous, but has no theorem for its truth
  value. The T and F entries in that column follow from the translation and need proving.
- Hofmann's theorem says which worlds a speaker who asserts the sentence can be committed to. The F
  entries in that column mean that such a world is excluded.
- Nobody has checked the four studies' treatment of this sentence against the papers. Elliott's
  has a record in `checks/`, with no sign-offs. The others have no record.
- No judgements for the two-bathroom scenarios have been collected for this RFC.

## Open questions

1. **Where should the table live?** Studies are limited to one paper, and `Generalizations/` may
   mention no framework. This RFC suggests a new top-level directory, `Comparisons/`, that may
   import studies and that no study may import. The pilot is being built there provisionally.
2. **Should the linking maps sit in the studies or beside the table?** In the studies they are
   maintained with the theory; beside the table they leave the studies alone.
3. **Are these four the right theories, and is the mixed case described fairly for each?**
