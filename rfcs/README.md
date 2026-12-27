# How changes are reviewed

> **Status: draft.** This process is a proposal. It takes effect if the maintainers accept it.

Linglib asks three different questions of a change, and different people are placed to answer them.

| Question | Who answers | Where it is recorded |
|---|---|---|
| Should the library be designed this way? | anyone, in an RFC; a maintainer decides | `rfcs/` |
| Is this good linguistics and good Lean? | the area reviewer | the pull request |
| Does the Lean say what the paper says? | a person who has read both | a sign-off in [`checks/`](../checks/README.md) |

Most changes need only the second.

## When to write an RFC

An RFC (request for comments) is a proposal of a page or two, discussed before the work is done. Write one to:

- add, replace or remove a definition that studies by different authors build on;
- decide how rival theories are compared, or what types they share to be compared;
- accept a label that calls a shared definition or assumption standard or contested, or change one;
- change this process, or the rules on where files go.

You do not need one to formalize a paper, add a language or data, prove something about existing
definitions, fix a mistake, or refactor without changing what a statement says. If a pull request
turns out to need one, a reviewer says so and points to this list.

## The life of an RFC

1. **Draft.** Copy [`0000-template.md`](0000-template.md) to `rfcs/0000-short-name.md`, fill it in, and
   open a **draft** pull request that contains only that file. Its number is the next free one, given
   when it is accepted or declined.
2. **Discuss.** Discussion happens on the pull request. The author edits the text to answer it, and
   adds serious objections to the RFC even where they are not adopted.
3. **Last call.** When discussion settles, an area reviewer or a maintainer announces a last call of ten days
   and says which way they lean. A substantial new objection ends the last call and reopens
   the discussion.
4. **Decide.** A maintainer accepts or declines, with a sentence of reasons. Both are merged, with
   the status filled in, so that the arguments can be found later. Silence is not agreement: if
   nobody who works on the topic has commented, the RFC can only be accepted as `provisional`.
5. **Build.** The work follows in ordinary pull requests that link the RFC. If building it shows
   that the design was wrong, amend the RFC in a new pull request.

The pull request must stay a draft until step 4. The `automerge` workflow merges a pull request
from a branch of this repository as soon as it is not a draft and its checks pass.

## Area reviewers

An area reviewer knows a subfield and is willing to look at changes to it. They check that a
definition is one the field would recognize, that rival accounts are treated fairly, and that the
change builds on what the library already has. They recommend; maintainers merge. Anyone may review
anything, and a record of useful reviews is how someone becomes an area reviewer.

| Area | Directories | Reviewers |
|---|---|---|
| Semantics | `Linglib/Semantics/`, `Linglib/Logic/` | *open* |
| Pragmatics and discourse | `Linglib/Pragmatics/`, `Linglib/Discourse/` | *open* |
| Syntax | `Linglib/Syntax/` | *open* |
| Morphology | `Linglib/Morphology/` | *open* |
| Phonology | `Linglib/Phonology/` | *open* |
| Processing | `Linglib/Processing/` | *open* |

A study goes to the reviewer for the theory it imports. While an area is open, its changes are
reviewed as they are now, and nothing waits for a reviewer who does not exist.

## Sign-offs

A sign-off records that a named person has read a source and the Lean and finds that they agree,
item by item. [`checks/README.md`](../checks/README.md) describes how to make one. It is separate from
the other two kinds of review:

- a merged pull request is not a sign-off, and a study can be merged unsigned;
- a sign-off says that a definition is faithful to its source, not that the field accepts it, which
  is a question for an RFC;
- only people sign.

Before an RFC proposes a definition as the standard one, the items it rests on should be signed.

## Labels

Whether a definition or assumption is standard or contested is recorded in `standing/<area>.toml`, a
format proposed in a [separate pull request](https://github.com/Vrier/linglib/pull/3). A label is
only proposed until its `rfc` field names an accepted RFC. The label file holds the evidence: the
surveys that present a definition as standard, or the rivals of a contested one and what separates
them. The RFC is where that evidence is argued over.

## Work drafted with AI

RFCs and code may be drafted with AI. The person who opens the pull request answers for its
content. An RFC says which of its claims a person has checked against the literature.

## Where this comes from

The RFC steps and the ten-day last call are cut down from
[Rust's RFC process](https://rust-lang.github.io/rfcs/introduction.html). The split between
reviewing and merging follows [mathlib](https://mathlib.org/contribute/pr-review.html), and area
reviewers are modelled on the reviewers and area maintainers of
[CSLib](https://github.com/leanprover/cslib/blob/main/GOVERNANCE.md).
