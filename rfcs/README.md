# Linglib RFCs

> **Status: draft.** This process is a proposal. It takes effect if the maintainers accept it.
>
> It is [Rust's RFC process](https://github.com/rust-lang/rfcs), cut down, with Rust's section names
> and much of its wording. Where Linglib departs from Rust, [the last section](#departures-from-rust)
> says so. How pull requests are reviewed and accepted is in
> [`DECISION_MAKING.md`](../DECISION_MAKING.md), which follows CSLib.

Many changes can be made and reviewed via the normal GitHub pull request workflow. Some changes though
are "substantial", and we ask that these be put through a bit of a design process and produce a
consensus among the people who work on the area. That is what an RFC (request for comments) is for.

## When you need to follow this process

You need to follow this process if you intend to make "substantial" changes to Linglib or to the
RFC process itself. That may include the following.

- Adding, replacing or removing a definition that studies by different authors build on.
- How rival theories are compared, or the types they share in order to be compared.
- Accepting a label that calls a shared definition or assumption standard or contested, or changing
  one.
- The rules on where files go.

Some changes do not require an RFC:

- Formalizing a paper, or adding a language or data.
- Proving something about existing definitions.
- Fixing a mistake.
- Rephrasing, reorganizing, refactoring, or otherwise "changing shape does not change meaning".

If you submit a pull request that makes a substantial change without going through the RFC process,
it may be closed with a polite request to submit an RFC first.

## Before creating an RFC

It is generally a good idea to pursue feedback beforehand, to ascertain that the RFC may be
desirable. [Open an issue](https://github.com/linglib-community/linglib/issues) first, as
[CONTRIBUTING](../CONTRIBUTING.md) already asks for any contribution you are unsure of. Encouraging feedback from a
maintainer, or from someone who works on the topic, is a good indication that the RFC is worth pursuing.

## What the process is

- Copy `rfcs/0000-template.md` to `rfcs/0000-my-feature.md` (where "my-feature" is descriptive).
  Don't assign an RFC number yet.
- Fill in the RFC. Put care into the details, and be honest about the drawbacks and alternatives.
- Submit a **draft** pull request that contains only the RFC. (It has to stay a draft until it is
  accepted, because the `automerge` workflow merges other pull requests from branches of this
  repository as soon as their checks pass.)
- Use the number of the pull request to rename the file, and update the "RFC PR" link at the top.
- Build consensus and integrate feedback. Make edits as new commits, and leave a comment on the pull
  request explaining your changes.
- At some point, a maintainer or an area reviewer will propose a "motion for final comment period"
  (FCP), along with a *disposition* for the RFC (merge, close, or postpone). This step is taken when enough of
  the tradeoffs have been discussed. It does not require consensus amongst all participants, but
  the argument for the disposition needs to have been clearly articulated.
- The FCP lasts ten calendar days, so that it is open for at least 5 business days. If substantial new
  arguments or ideas are raised, the FCP is canceled, and the RFC goes back into development.
- A maintainer makes the final decision. The pull request is either merged or closed. If the
  reasoning is not clear from the discussion, they add a comment describing the rationale.

## The RFC life-cycle

Once an RFC is merged it is "active", and may be implemented in ordinary pull requests that link it.
Being "active" is not a rubber stamp: it does not mean the work will ultimately be merged. The author
of an RFC is not obligated to implement it.

An RFC closed with the `postponed` label is one that we do not want to evaluate until some time in
the future. It may be re-opened when the time is right.

## Departures from Rust

- **RFCs live in this repository**, not one of their own.
- **There are no sub-teams yet**, so one maintainer can start an FCP and decide. In Rust all members of
  the sub-team sign off first.
- **An issue comes first where Rust uses a forum**, since Linglib discusses things on its issue tracker.
- **The template has one more section**, *Faithfulness to sources*, because Lean cannot check that a
  definition says what the literature says. It links to the sign-offs in [`checks/`](../checks/README.md).
- **Prior art carries more weight.** For a definition or a label it is where the rivals are argued
  over. The label itself, and its evidence, would be recorded in `standing/<area>.toml`, a format proposed in
  a [separate pull request](https://github.com/Vrier/linglib/pull/3).

Rust's RFC repository is licensed under Apache 2.0 or MIT.
