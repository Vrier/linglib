# Decision making

> **Status: draft.** This document is a proposal. It takes effect if the maintainers accept it.
>
> It is a shortened version of CSLib's
> [`DECISION_MAKING.md`](https://github.com/leanprover/cslib/blob/main/DECISION_MAKING.md) and
> [`GOVERNANCE.md`](https://github.com/leanprover/cslib/blob/main/GOVERNANCE.md), and keeps much of
> their wording. CSLib is licensed under Apache 2.0, as Linglib is.

Substantial changes to the design of the library go through an [RFC](rfcs/README.md) first. This
document is about the pull requests themselves.

## Review

Reviews are not restricted to reviewers or maintainers. We welcome reviews from all contributors and
consider reviewing work an important contribution in its own right.

We expect all review comments to be constructive and aimed at improving the contribution. Whenever
possible, comments should be grounded in concrete examples. Reviewers should consider whether a
contribution can build on existing definitions rather than introducing parallel ones. Alternatives can
be valuable, and are often the point where linguists disagree, but contributors should explain
the motivation and the relationship to existing approaches.

Review and acceptance are distinct: a review provides scrutiny of a contribution; acceptance
authorises its inclusion.

A **sign-off** is a third thing. It records that a named person has read a source and the Lean and finds
that they agree, as [`checks/README.md`](checks/README.md) describes. A pull request can be accepted
with nothing signed. Only people sign.

## Acceptance

A pull request that implements an RFC, or changes a definition that studies by different authors
build on, must:

1. be approved by at least one maintainer, who is not its author where there is another; and
2. have all of its substantive parts reviewed.

A reviewer may vouch for the whole or only for particular parts, and should say which. For other pull
requests review is welcome but not required. (CSLib requires it for every pull request. Linglib does not
yet have the reviewers for that.)

The decision to merge is made by a maintainer.

## Disagreement

An objection should be treated as a request to resolve a substantive concern, rather than as a vote
against a contribution. If a reviewer or maintainer raises an objection, the pull request should not
be merged while it remains unresolved.

Consensus does not require that every participant prefer the final outcome. It means that objections
have been considered and resolved sufficiently for the project to move forwards. When disagreement
cannot be resolved, the lead maintainer decides.

Whether a theory is right is not something a pull request has to settle. Where linguists
disagree, the library can hold both theories.

## Area reviewers

Area reviewers are trusted contributors who provide regular review for a part of the library, both as
subject-matter experts and as reviewers of Lean. Regularly providing thoughtful reviews is how
contributors establish the trust that may lead to an invitation.

| Area | Directories | Reviewers |
|---|---|---|
| Semantics | `Linglib/Semantics/`, `Linglib/Logic/` | *open* |
| Pragmatics and discourse | `Linglib/Pragmatics/`, `Linglib/Discourse/` | *open* |
| Syntax | `Linglib/Syntax/` | *open* |
| Morphology | `Linglib/Morphology/` | *open* |
| Phonology | `Linglib/Phonology/` | *open* |
| Processing | `Linglib/Processing/` | *open* |

A study goes to the reviewer for the theory it imports. Nothing waits for a reviewer who does not exist.
Once areas have reviewers, a `CODEOWNERS` file can request them automatically, as in CSLib.

## The role of AI

As in [mathlib](https://mathlib.org/contribute/index.html) and CSLib, if you use AI, explain in the pull
request description which tools you used and how. This is useful context for reviewers, since
tools make different mistakes than humans. The person who opens a pull request answers for all of it,
and an RFC says which of its claims a person has checked. mathlib also requires pull request
descriptions, issues and comments to be written by a person. Whether Linglib should is for
the maintainers to decide.
