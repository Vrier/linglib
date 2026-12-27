# Standing

Linguists disagree about which definitions and assumptions to adopt, so the library does not have
one canon. The files here record, area by area, which definitions and assumptions are standard and
which are contested, with the evidence. A script then says what follows from the assumptions you
choose to accept.

Three questions about a definition are kept apart:

| Question | Where it is answered |
|---|---|
| Is it **faithful**: does the Lean say what its source says? | A person's sign-off, in [`checks/`](../checks/README.md) |
| Is it **standard**: is it the version most work starts from? | A label here |
| Is it **contested**: do published works disagree about adopting it? | A label here |

A definition can be faithful to its source and contested, or standard and not yet checked.
Something without a label is not thereby one or the other: nobody has said.

## The files

There is one file per area, `standing/<area>.toml`, with one item per declaration:

```toml
area = "conditionals"
title = "Counterfactual conditionals"

[[item]]
decl = "Conditional.LimitAssumption"
kind = "assumption"                      # or "definition"
label = "contested"                      # or "standard"
says = "Each antecedent-world has a closest one at least as close."
accept = ["stalnaker-1968"]              # works that adopt it, by key in references.bib
reject = ["lewis-1973b"]                 # works that do not
rivals = []                              # declarations of what is adopted instead
separated_by = ["Lewis1973b.minimals_lineSim"]   # theorems that show where the sides part
case = "*If this line were over an inch long, …*"    # the judgement at issue
notes = "What a reader should know about the label."
rfc = "rfcs/0001-….md"                   # the accepted RFC, a file or an address; leave out until
                                         # there is one

[[item.survey]]                          # evidence for the label
key = "egre-rott-2021"
at = "§3.2.1"
says = "Most researchers are ready to endorse it, while Lewis rejects it."
```

* **`standard`** needs two surveys, that is handbook articles, encyclopedia entries or textbooks,
  that present it as the usual version. It does not mean undisputed, so a standard definition may
  also list `rivals`.
* **`contested`** needs a work that accepts it, a work that rejects it, and a theorem that shows what
  is at stake.
* **`rfc`** is what makes a label accepted. Without it a label is shown as proposed. Anyone can propose
  one, with or without an agent, but people accept it.

A label is about a use. The files say what a definition is being judged as, here as an analysis of
the counterfactual.

## What follows

What an assumption brings is not written in these files, since it could then be wrong. It is read from
the theorems of the library:

```
python3 scripts/standing.py assume conditionals LimitAssumption IsCentered
python3 scripts/standing.py assume conditionals StalnakerAssumption --about might
python3 scripts/standing.py assume conditionals          # what holds with none of them
```

This lists the theorems that say what a chosen assumption amounts to, the theorems that assume only
what you accepted, and whatever else each one needs. An assumption that follows from the chosen ones is
added, with the theorem that shows it: accepting `StalnakerAssumption` brings `LimitAssumption`.

It finds an assumption only under its name. A theorem that writes the assumption out, or
assumes something stronger, is not found, and an assumption with no name in the library cannot be
labelled. Nor does it combine theorems: it lists what has been proved, not all that could be.

Assumptions can be combined only within a family of theories that shares its basic types. Theories
that do not, such as a static and a dynamic theory of anaphora, are compared by what they predict.

## Commands

```
python3 scripts/standing.py check  [AREA ...]       # fields, citations, and names in Lean
python3 scripts/standing.py show   AREA             # the labels and their evidence, as Markdown
python3 scripts/standing.py assume AREA [NAME ...] [--about DEFINITION]
```

All but `show` need the library's modules, and build those they read; `--no-build` skips that when
they are built already.
