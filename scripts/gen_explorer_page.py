#!/usr/bin/env python3
"""Generate the explorer, a page of `Comparisons/` with two views for each phenomenon.

The first is a summary in words: what each theory says, what it predicts, which reported judgments it
fits, and where theories differ with no judgment reported. The second is its Lean: the definitions and
the statements of the theorems as the files write them, and the axioms that the theorems rest on. `Comparisons/Explorer.lean` and `Comparisons/CounterfactualsExplorer.lean` compute
the tables, so run `lake build Comparisons` first. The labels of the assumptions about counterfactuals
are read from `standing/conditionals.toml`, and the sign-offs of the studies from `checks/`.

Usage, from the repository root:

    python3 scripts/gen_explorer_page.py               # write .lake/build/doc-site/explorer/index.html
    python3 scripts/gen_explorer_page.py --out DIR     # write DIR/index.html
    python3 scripts/gen_explorer_page.py --standalone  # leave out the site's menu and script, for a
                                                       # copy that is read away from linglib.io

Dependencies: pure stdlib + `lake`.
"""

import argparse
import html
import json
import re
import subprocess
import sys
import tempfile
import tomllib
from itertools import combinations
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import checks  # noqa: E402
import gen_bibliography_page as bibliography  # noqa: E402
import site_shell  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
TEMPLATE = ROOT / "scripts" / "explorer_page" / "template.html"
STANDING = ROOT / "standing" / "conditionals.toml"
DEFAULT_OUT = ROOT / ".lake" / "build" / "doc-site" / "explorer"

# The axioms of Lean's own logic, which mathlib uses throughout.
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

TABLES = """import Comparisons.Explorer
import Comparisons.CounterfactualsExplorer

def main : IO Unit := IO.print
  (Lean.Json.mkObj [("topics", Explorer.json), ("counterfactuals", Counterfactuals.json)]).compress
"""

DECLARATIONS = """import Comparisons.Explorer
import Comparisons.CounterfactualsExplorer
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let out ← [NAMES].mapM fun n ↦ do
    let some r ← liftCoreM (findDeclarationRanges? n) | throwError "{n} has no place in a file"
    let some m := env.getModuleIdxFor? n | throwError "{n} is not imported"
    let axioms ← liftCoreM (collectAxioms n)
    let theorem? := match env.find? n with | some (.thmInfo _) => true | _ => false
    return Json.mkObj [("name", toJson n.toString), ("module", toJson env.header.moduleNames[m]!.toString),
      ("lines", toJson [r.range.pos.line, r.range.endPos.line]), ("theorem", toJson theorem?),
      ("axioms", toJson (axioms.toList.map toString))]
  IO.println (toJson out).compress
"""


def lean(source, *flags):
    """What Lean prints for a file that imports built modules."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Export.lean"
        path.write_text(source, encoding="utf-8")
        run = subprocess.run(["lake", "env", "lean", *flags, str(path)], cwd=ROOT,
                             capture_output=True, text=True)
    if run.returncode != 0:
        sys.exit(f"FATAL: {(run.stderr or run.stdout).strip()}")
    return json.loads(run.stdout)


def esc(s):
    return html.escape(str(s))


def prose(s):
    """Text with `*...*` for a cited expression and `≤_w` for a subscript."""
    s = re.sub(r"[*`]([^*`]+)[*`]", r"<i>\1</i>", esc(" ".join(s.split())))
    return re.sub(r"(≤|&lt;)_w", r"\1<sub>w</sub>", s)


def listed(items):
    return ", ".join(items[:-1]) + " and " + items[-1] if len(items) > 1 else "".join(items)


def table(head, rows, cls=""):
    """A table whose first cell in each row names it. A cell is HTML, or HTML with a class."""
    def cell(c, tag="td"):
        text, kind = c if isinstance(c, tuple) else (c, "")
        return f'<{tag}{f" class={chr(34)}{kind}{chr(34)}" if kind else ""}>{text}</{tag}>'
    body = "".join("<tr>" + cell(r[0], 'th scope="row"').replace('</th scope="row">', "</th>")
                   + "".join(cell(c) for c in r[1:]) + "</tr>" for r in rows)
    top = "<tr>" + "".join(f'<th scope="col">{h}</th>' for h in head) + "</tr>"
    return f'<div class="scroll"><table class="{cls}"><thead>{top}</thead><tbody>{body}</tbody></table></div>'


class Library:
    """The declarations and works that the pages name."""

    def __init__(self, names, base):
        listing = ", ".join(f"``{n}" for n in sorted(names))
        self.decls = {d["name"]: d for d in lean(DECLARATIONS.replace("NAMES", listing))}
        self.base = base
        self.entries = {key: (kind, fields) for kind, key, fields in
                        bibliography.parse_bib(bibliography.BIB.read_text(encoding="utf-8"))}
        self.ledger = checks.load_ledger()

    def file(self, module):
        path = module.replace(".", "/") + ".lean"
        return f'<a href="{self.base}/{path}"><code>{esc(path)}</code></a>'

    def name(self, name, short=False):
        """A link to a declaration, by its last component alone if `short`."""
        d = self.decls[name]
        path = d["module"].replace(".", "/") + ".lean"
        first, last = d["lines"]
        return f'<a href="{self.base}/{path}#L{first}-L{last}"><code>{esc(name.split(".")[-1] if short else name)}</code></a>'

    def code(self, name):
        """A definition whole or a theorem's statement, as its file writes it, under its name."""
        d = self.decls[name]
        text = checks.source_text({**d, "kind": "theorem" if d["theorem"] else "def"})
        if text is None:
            sys.exit(f"FATAL: the statement of {name} was not found")
        return f"<div class=\"decl\">{self.name(name)}<pre>{esc(text)}</pre></div>"

    def cite(self, key, place=""):
        """A work as author and year, with its address as the bibliography page gives it."""
        _, fields = self.entries[key]
        people = [bibliography.tex_text(re.split(r",| (?=\S+$)", p.strip())[0]) if "," in p
                  else bibliography.tex_text(p.strip()).split()[-1]
                  for p in fields.get("author", fields.get("editor", "")).split(" and ")]
        who = (" & ".join([", ".join(people[:-1]), people[-1]] if len(people) > 1 else people)
               if len(people) < 4 else people[0] + " et al.")
        doi, url = fields.get("doi"), fields.get("url")
        href = f"https://doi.org/{doi}" if doi else url
        text = f"{esc(who)} {fields['year']}"
        title = esc(bibliography.tex_text(fields["title"]))
        return (f'<a href="{esc(href)}" title="{title}">{text}</a>' if href else text) \
            + (f", {esc(place)}" if place else "")

    def axioms(self, names):
        """What the theorems rest on, in a sentence."""
        used = {a for n in names for a in self.decls[n]["axioms"]}
        if "sorryAx" in used:
            return "Some proof is incomplete (<code>sorry</code>): " + ", ".join(
                self.name(n) for n in names if "sorryAx" in self.decls[n]["axioms"])
        extra = sorted(used - STANDARD_AXIOMS)
        return "All proofs are complete" + (f", and use {', '.join(extra)}." if extra else
                                            ", and use no axioms beyond Lean's standard three.")

    def signed(self, key):
        """How many of a source's items a person has signed off."""
        path = checks.ROOT / "checks" / f"{key}.toml"
        if not path.exists():
            return "no record"
        with path.open("rb") as f:
            items = tomllib.load(f).get("item", [])
        return f"{sum((key, i['id']) in self.ledger for i in items)} of {len(items)} items"


OUTCOMES = {"true": ("true", "true"), "false": ("false", "false"),
            "both": ("true and false", "both"), "gap": ("neither", "gap")}


def outcome(text):
    """An outcome as a cell. A presupposition can fail with a truth value or without one."""
    word, kind = OUTCOMES[text.split()[0]]
    if text.endswith("failure"):
        word = "presupposition fails" if kind == "gap" else f"{word}, but presupposition fails"
    return word, f"v {kind}"


def fit(f):
    """How a theory stands to a judgment, in a word."""
    return {"fits": "fits", "clashes": "doesn't fit", "silent": "not worked out"}[f] if isinstance(f, str) \
        else "depends"


def section(title, body):
    return f"<h3>{title}</h3>\n{body}\n"


def view(id, topic, title, body, other):
    """A view, with a link to the other one of its topic."""
    return (f'<section id="{id}" data-topic="{topic}"><h2>{esc(title)}</h2>'
            f'{f"""<p class="note">{other}</p>""" if other else ""}{body}</section>\n')


def names_of(x):
    return ([x["derivation"], *x["scenarios"]] + [n for t in x["theories"] for n in t["definitions"]]
            + [q["proof"] for q in x["theories"] + x["evidence"] + x["results"]]
            + [d["proof"] for a in x["additions"] for d in a["derived"]])


class Topic:
    """The views of one comparison of theories."""

    def __init__(self, x, outcomes, lib):
        self.x, self.outcomes, self.lib = x, outcomes, lib
        self.id, self.title = x["id"], x["title"]
        self.names = [esc(t["name"]) for t in x["theories"]]
        self.cases = [(i, c, s) for i, q in enumerate(x["sentences"], 1)
                      for c, s in zip(q["cases"], q["scenarios"])]
        self.plain = [v[0] for v in x["variants"]]
        self.judged = {c for e in x["evidence"] for c in e["cases"]}
        groups = {}
        for t in range(len(self.names)):
            groups.setdefault(tuple(self.out(t, c) for _, c, _ in self.cases), []).append(t)
        # Theories with the same outcome in every case share a column.
        self.groups = list(groups.values())

    def label(self, c):
        i, _, s = next(q for q in self.cases if q[1] == c)
        return f"({i}) {esc(s)}" if len(self.x["sentences"]) > 1 else esc(s)

    def out(self, t, c):
        return self.plain[t]["out"][c]

    def differ(self, c):
        return len({self.out(t, c) for t in range(len(self.names))}) > 1

    def example(self, i):
        """The number of a judgment, after those of the sentences, linked to it."""
        n = len(self.x["sentences"]) + i + 1
        return f'<a href="#{self.id}-{n}">({n})</a>'

    # The summary

    def theories(self):
        rows = []
        for i, t in enumerate(self.x["theories"]):
            conditions = "".join(f'<div><span class="note">{esc(a)}</span> {prose(b)}</div>'
                                 for a, b in t["conditions"])
            rows.append([f'<b>{self.names[i]}</b><div class="note">{self.lib.cite(t["key"])}</div>'
                         f'<div class="note"><a href="#{self.id}-lean-{i + 1}">Lean definition</a></div>',
                         prose(t["source"][0].upper() + t["source"][1:]) + ".", conditions])
        return table(["Theory", "In brief", "Truth conditions"], rows, "text stack")

    def predictions(self):
        head = ["", *(",<br>".join(self.names[t] for t in g) for g in self.groups), "Judgments"]
        rows = []
        for i, q in enumerate(self.x["sentences"], 1):
            form = f' <span class="note">{esc(q["form"])}</span>' if q["form"] else ""
            rows.append(f'<tr class="sentence"><th colspan="{len(head)}" scope="colgroup">'
                        f'({i}) <i>{esc(q["text"])}</i>{form}</th></tr>')
            for c, s in zip(q["cases"], q["scenarios"]):
                links = ", ".join(self.example(j) for j, e in enumerate(self.x["evidence"]) if c in e["cases"])
                cells = "".join('<td class="{1}">{0}</td>'.format(*outcome(self.outcomes[self.out(g[0], c)]))
                                for g in self.groups)
                rows.append(f'<tr{" class=" + chr(34) + "differ" + chr(34) if self.differ(c) else ""}>'
                            f'<th scope="row">{esc(s)}</th>{cells}'
                            f'<td>{links or ("none" if self.differ(c) else "")}</td></tr>')
        top = "".join(f'<th scope="col">{h}</th>' for h in head)
        shared = [listed([self.names[t] for t in g]) for g in self.groups if len(g) > 1]
        return (f'<div class="scroll"><table class="predictions"><thead><tr>{top}</tr></thead>'
                f'<tbody>{"".join(rows)}</tbody></table></div>'
                '<p class="note">The theories differ in the rows in bold.'
                + "".join(f" {g} predict the same in every row." for g in shared)
                + (' “Neither” is a truth-value gap.' if any("gap" in self.outcomes[o].split()
                   and not self.outcomes[o].endswith("failure") for v in self.plain for o in v["out"]) else "")
                + "</p>")

    def condition(self, text):
        """What a fit depends on, with the outcomes it quotes in the words of the table."""
        words = {f'"{o}"': f"<i>{outcome(o)[0]}</i>" for o in self.outcomes}
        return re.sub(r'"[^"]*"', lambda m: words.get(m[0], esc(m[0])), text)

    def judgments(self):
        blocks = []
        for i, e in enumerate(self.x["evidence"]):
            n = len(self.x["sentences"]) + i + 1
            stand = {}
            for name, v in zip(self.names, self.plain):
                f = v["fit"][i]
                stand.setdefault(fit(f), []).append(
                    f'{name}, only if {self.condition(f["onlyIf"])}' if isinstance(f, dict) else name)
            rows = "".join(f"<dt>{word[0].upper() + word[1:]}</dt><dd>{'; '.join(stand[word])}</dd>"
                           for word in sorted(stand, key=lambda w: (w != "fits", w != "doesn't fit")))
            blocks.append(f'<div class="judgment" id="{self.id}-{n}"><p class="example"><span>({n})</span> '
                          f'<span><i>{esc(e["sentence"])}</i> <span class="note">{self.lib.cite(e["key"], e["place"])}'
                          f'</span></span></p><p><b>Reported:</b> {prose(e["report"])}</p><dl>{rows}</dl>'
                          f'<p class="note">{prose(e["bearing"])}</p></div>')
        return "".join(blocks)

    def untested(self):
        """The cases in which theories differ and no judgment is reported, with what each predicts."""
        items = []
        for i, c, s in self.cases:
            if not self.differ(c) or c in self.judged:
                continue
            values = {}
            for t, name in enumerate(self.names):
                values.setdefault(outcome(self.outcomes[self.out(t, c)])[0], []).append(name)
            items.append(f'<li><i>{esc(self.x["sentences"][i - 1]["text"])}</i> ({self.label(c)})<br>'
                         + "; ".join(f"<b>{v}</b> for {listed(ns)}" for v, ns in values.items()) + "</li>"
                         if len(self.x["sentences"]) == 1 else
                         f'<li>({i}) <i>{esc(self.x["sentences"][i - 1]["text"])}</i> Scenario: {esc(s)}.<br>'
                         + "; ".join(f"<b>{v}</b> for {listed(ns)}" for v, ns in values.items()) + "</li>")
        return f'<ul>{"".join(items)}</ul>' if items else \
            "<p>None. Linglib has a judgment for every case in which these theories differ.</p>"

    def changes(self, i):
        """What an added assumption does to the fit of each theory, for theories where it does something."""
        effects = {}
        plural = {"now fits": "now fit", "no longer fits": "no longer fit", "cannot fit": "cannot fit"}
        for t, vs in enumerate(self.x["variants"]):
            v = next((v for v in vs if v["add"] == [i]), None)
            if not v:
                continue
            pairs = [(self.example(j), old, new) for j, (old, new) in
                     enumerate(zip(self.plain[t]["fit"], v["fit"])) if old != new]
            parts = [("now fits", [e for e, _, new in pairs if new == "fits"]),
                     ("no longer fits", [e for e, old, new in pairs if new == "clashes" and old == "fits"]),
                     ("cannot fit", [e for e, old, new in pairs if new == "clashes" and old != "fits"])]
            change = tuple((word, listed(es)) for word, es in parts if es)
            if change:
                effects.setdefault(change, []).append(self.names[t])
        return [f"<b>{listed(ns)}</b> " + ", and ".join(f"{plural[w] if len(ns) > 1 else w} {es}" for w, es in change)
                for change, ns in effects.items()]

    def additions(self):
        rows = [[f'{esc(a["name"][0].upper() + a["name"][1:])}<div class="note">{prose(a["source"])}</div>',
                 "".join(f"<div>{text}.</div>" for text in self.changes(i))]
                for i, a in enumerate(self.x["additions"]) if self.changes(i)]
        if not rows:
            return ""
        return section("If an assumption is added", table(["Assumption", "What changes"], rows, "text")
                       + f'<p class="note">Computed from the predictions above. The <a href="#{self.id}-lean">Lean '
                         "view</a> says which are also proved of a theory's own model.</p>")

    def body(self):
        x, lib = self.x, self.lib
        items = lambda xs: "<ul>" + "".join(f"<li>{prose(i)}</li>" for i in xs) + "</ul>"  # noqa: E731
        return (f'<p class="lead">{prose(x["issue"])}</p>'
                + section("The theories", self.theories())
                + section("What they predict", self.predictions())
                + section("What speakers report", self.judgments())
                + section("Differences with no judgment yet", self.untested())
                + self.additions()
                + section("Also proved", "<ul>" + "".join(
                    f'<li>{prose(r["text"])} <span class="note">{lib.name(r["proof"], short=True)}</span></li>'
                    for r in x["results"]) + "</ul>")
                + section("What this comparison assumes", items(x["assumed"]))
                + section("What it leaves out", items(x["missing"])))

    # The Lean

    def code(self):
        blocks = []
        proofs = [t["proof"] for t in self.x["theories"]]
        for i, t in enumerate(self.x["theories"], 1):
            blocks.append(f'<h4 id="{self.id}-lean-{i}">{esc(t["name"])} <span class="note">'
                          f'{self.lib.cite(t["key"])}</span></h4>'
                          + "".join(self.lib.code(n) for n in t["definitions"])
                          + (self.lib.code(t["proof"]) if proofs.count(t["proof"]) == 1 else ""))
        shared = [n for n in dict.fromkeys(proofs) if proofs.count(n) > 1]
        return "".join(blocks) + (("<h4>The truth conditions of several theories</h4>"
                                   + "".join(self.lib.code(n) for n in shared)) if shared else "")

    def additions_table(self):
        rows = []
        for i, a in enumerate(self.x["additions"]):
            for t, vs in enumerate(self.x["variants"]):
                v = next((v for v in vs if v["add"] == [i]), None)
                proof = next((d["proof"] for d in a["derived"] if d["theory"] == t), None)
                if not v:
                    continue
                changed = [f"{self.label(c)}: {outcome(self.outcomes[self.out(t, c)])[0]} to "
                           f"{outcome(self.outcomes[v['out'][c]])[0]}"
                           for _, c, _ in self.cases if v["out"][c] != self.out(t, c)]
                if changed or proof:
                    rows.append([esc(a["name"]), self.names[t], "<br>".join(changed) or "nothing",
                                 self.lib.name(proof, short=True) if proof else "computed on the table only"])
        return table(["Assumption", "Theory", "Outcomes that change", "Proved of the theory's model"], rows, "text")

    def files(self):
        rows = [["Comparison", self.lib.file(self.x["file"].removesuffix(".lean").replace("/", ".")), ""]]
        for t in self.x["theories"]:
            modules = dict.fromkeys(self.lib.decls[n]["module"] for n in t["definitions"] + [t["proof"]])
            rows.append([esc(t["name"]), "<br>".join(self.lib.file(m) for m in modules
                                                     if m.replace(".", "/") + ".lean" != self.x["file"])
                         or "stated in the comparison", self.lib.signed(t["key"])])
        return table(["", "File", "Signed off against the paper"], rows)

    def lean_body(self):
        x, lib = self.x, self.lib
        proved = {*(q["proof"] for q in x["theories"] + x["evidence"] + x["results"]), x["derivation"],
                  x["scenarios"][1]}
        return (f"<p>{lib.axioms(sorted(proved))}</p>"
                + section("Theories", self.code())
                + section("Scenarios", "".join(lib.code(n) for n in x["scenarios"]))
                + section("The predictions follow from the models", lib.code(x["derivation"]))
                + section("Judgments", "".join(
                    f'<p>{self.example(i)} <i>{esc(e["sentence"])}</i></p>{lib.code(e["proof"])}'
                    for i, e in enumerate(x["evidence"])))
                + section("Further theorems", "".join(
                    f'<p>{prose(r["text"])}</p>{lib.code(r["proof"])}' for r in x["results"]))
                + (section("Added assumptions", self.additions_table()) if x["additions"] else "")
                + section("Files", self.files()))

    def row(self):
        fits = [n for n, v in zip(self.names, self.plain) if all(f == "fits" for f in v["fit"])]
        untested = sum(self.differ(c) and c not in self.judged for _, c, _ in self.cases)
        count = f"all {len(fits)}" if len(fits) == len(self.names) else \
            f'{"; ".join(fits) or "none"} <span class="note">of {len(self.names)}</span>'
        return [f'<a href="#{self.id}"><b>{esc(self.title)}</b></a>'
                f'<div><i>{esc(self.x["sentences"][0]["text"])}</i></div>',
                prose(self.x["issue"]), count, str(untested)]


CLAUSES = ["Conditional.variablyStrictImp", "Conditional.might"]


class Counterfactuals:
    """The view of the assumptions about similarity behind counterfactuals."""

    id, title = "counterfactuals", "Counterfactuals"
    NAMES = CLAUSES + ["Counterfactuals.would", "Counterfactuals.Assumption.Holds",
                       "Counterfactuals.Inference.Holds", "Counterfactuals.Follows"]

    def __init__(self, x, lib):
        self.x, self.lib = x, lib
        with STANDING.open("rb") as f:
            self.standing = {i["decl"]: i for i in tomllib.load(f)["item"]}
        self.follows = x["follows"]
        n = len(x["assumptions"])
        # What each choice brings with it: the choices of a class make the same inferences valid.
        weak, center, limit, unique = (1 << i for i in range(n))

        def closure(m):
            m |= weak if m & center else 0
            m |= limit if m & unique else 0
            return m | center if m & unique and m & weak else m
        self.closure = closure
        self.columns = sorted((m for m in range(1 << n) if closure(m) == m), key=lambda m: (m & 12, m))
        self.whose = {weak | center: "Lewis", (1 << n) - 1: "Stalnaker"}

    @staticmethod
    def names_of(x):
        return (Counterfactuals.NAMES + [a["decl"] for a in x["assumptions"]]
                + [x[k] for k in ("proof", "closestProof", "centeringProof", "totalityProof")])

    @staticmethod
    def say(st):
        op, a, *c = [re.sub("∨", "or", re.sub("∧", "and", s.replace("¬", "not "))) for s in st]
        return {"would": f"if {a}, would {''.join(c)}", "might": f"if {a}, might {''.join(c)}", "true": a,
                "possible": f"{a} is possible",
                "either": f"if {a}, would {''.join(c)}, or if {a}, would not {''.join(c)}"}[op]

    def schema(self, p):
        if p["name"].startswith("Conjoining"):
            return "if A, would B, for each B of a set that entails C ⊢ if A, would C"
        return f'{"; ".join(map(self.say, p["premises"]))} ⊢ {self.say(p["conclusion"])}'.strip()

    def matrix(self):
        head = ["", *(self.whose.get(m, "") for m in self.columns)]
        rows = [[f'<b>{esc(a["name"])}</b>', *(("●" if m >> i & 1 else "", "v") for m in self.columns)]
                for i, a in enumerate(self.x["assumptions"])]
        rows += [[f'{esc(p["name"])}<div class="note">{esc(self.schema(p))}</div>',
                  *(("✓", "v true") if self.follows[m][i] else ("", "v") for m in self.columns)]
                 for i, p in enumerate(self.x["inferences"])]
        return (table(head, rows)
                + '<p class="note">● assumed or implied, ✓ valid, blank not valid. A column is a choice of assumptions, '
                  "and choices that imply the same ones share a column.</p>" + self.lib.code(self.x["proof"])
                + self.lib.code(self.x["centeringProof"]))

    def countermodels(self):
        def worlds(mask):
            return "{" + ", ".join(str(v or "@") for v in range(4) if mask >> v & 1) + "}"
        rows = []
        for e in self.x["counterexamples"]:
            p = self.x["inferences"][e["inference"]]
            used = json.dumps([p["premises"], p["conclusion"]])
            order = " &lt; ".join(" ~ ".join(str(v or "@") for v, r in enumerate(e["rank"]) if r == k)
                                  for k in sorted(set(e["rank"])))
            rows.append([esc(p["name"]), order,
                         "<br>".join(f"{n} = {worlds(m)}" for n, m in zip("ABC", e["props"]) if n in used),
                         "<br>".join(f"{esc(t)}: {worlds(m)}" for t, m in e["closest"]),
                         listed([esc(a["name"].removeprefix("The ")) for a, ok in
                                 zip(self.x["assumptions"], e["satisfies"]) if ok])])
        return (table(["Fails", "Closeness to @", "Propositions", "Closest worlds", "Satisfies"], rows)
                + "<p>Conjoining infinitely many consequents has no finite countermodel. It fails for "
                  "<i>if this line were over an inch long</i>, where every length over an inch has a closer one.</p>")

    def label(self, decl):
        """What the label of a definition or assumption is, and who accepts or rejects it."""
        i, cite = self.standing[decl], self.lib.cite
        parts = [f'{esc(i["label"].capitalize())}{"" if "rfc" in i else " (proposed)"}.']
        parts += [f"{word} by {listed([cite(k) for k in i[key]])}."
                  for word, key in (("Accepted", "accept"), ("Rejected", "reject")) if i.get(key)]
        return " ".join(parts)

    def survey(self, decl):
        """What the surveys say of it, from `standing/`."""
        i, cite = self.standing[decl], self.lib.cite
        surveys = "".join(f'<li>{cite(q["key"], q["at"])}: {prose(q["says"])}</li>' for q in i.get("survey", []))
        return f'<p>{self.label(decl)} {prose(i.get("notes", ""))}</p><ul class="note">{surveys}</ul>'

    def needs(self, i):
        """The weakest choices of assumptions that make an inference valid, as indices of `columns`."""
        valid = [m for m in self.columns if self.follows[m][i]]
        return [m for m in valid if not any(k != m and k & m == k for k in valid)]

    def inferences(self):
        def words(i):
            needs = self.needs(i)
            if not needs:
                return "fails whatever is assumed"
            return "; or ".join(self.choice(m) for m in needs)
        yes = lambda ok: ("valid", "v true") if ok else ("not valid", "v false")  # noqa: E731
        whose = {w: m for m, w in self.whose.items()}
        rows = []
        for i in sorted(range(len(self.x["inferences"])),
                        key=lambda i: (len(self.needs(i)) == 0, self.needs(i))):
            p = self.x["inferences"][i]
            rows.append([f'<b>{esc(p["name"])}</b><div>{esc(self.schema(p))}</div>', words(i),
                         yes(self.follows[whose["Lewis"]][i]), yes(self.follows[whose["Stalnaker"]][i])])
        return table(["Inference", "Needs", "Lewis", "Stalnaker"], rows, "text")

    def choice(self, m):
        """A choice of assumptions, without those that the others imply."""
        kept = m
        for i in range(len(self.x["assumptions"])):
            if kept >> i & 1 and self.closure(kept & ~(1 << i)) == m:
                kept &= ~(1 << i)
        return listed([esc(a["name"]) for i, a in enumerate(self.x["assumptions"]) if kept >> i & 1]) or "none"

    def body(self):
        x, lib = self.x, self.lib
        examples = "".join(
            f'<dt>{esc(p["name"])}</dt><dd>{prose(p["example"])}{" " + lib.cite(p["key"]) if p["key"] else ""}</dd>'
            for p in x["inferences"] if p["example"])
        assumptions = [[f'<b>{esc(a["name"])}</b>', f'{prose(self.standing[a["decl"]]["says"])}<div class="note">{prose(a["condition"])}</div>',
                        self.label(a["decl"])]
                       for a in x["assumptions"]]
        return ('<p class="lead">Which inferences with <i>would</i>-counterfactuals are valid depends on what is assumed '
                "about similarity between worlds.</p>"
                + section("The assumptions", table(["Assumption", "Says", "Status"], assumptions, "text")
                          + "<p>Centering implies weak centering. Uniqueness implies the Limit Assumption and, with weak "
                            'centering, implies centering.</p><p class="note">The labels are proposals drawn from '
                            "surveys, and nobody has signed them off.</p>")
                + section("Which inferences need which assumptions", self.inferences()
                          + '<p class="note">Lewis has centering. Stalnaker has all four. ⊢ is read as “so”.</p>')
                + section("Examples", f'<dl class="examples">{examples}</dl>')
                + section("Countermodels", '<p>One for each inference that can fail. @ is the actual world and the others are '
                          "numbered. &lt; is closer to @, and ~ equally close.</p>" + self.countermodels())
                + section("What this comparison assumes",
                          "<ul><li>Closeness ranks any two worlds, possibly as equally close. "
                          "If it did not, rational strengthening could fail.</li><li>Every world is accessible from "
                          "every other.</li><li><i>Might</i> is the dual of <i>would</i>, which Stalnaker "
                          "rejects.</li></ul>"))

    def lean_body(self):
        lib, x = self.lib, self.x
        proofs = [x[k] for k in ("proof", "closestProof", "centeringProof", "totalityProof")]
        return (f"<p>{lib.axioms(proofs)}</p>"
                + section("Semantics", "".join(f'<p>{prose(self.standing[d]["says"])}</p>{self.survey(d)}{lib.code(d)}'
                                               for d in CLAUSES) + lib.code("Counterfactuals.would"))
                + section("Assumptions", "".join(
                    f'<h4>{esc(a["name"])}</h4><p>{prose(a["condition"])}</p>{self.survey(a["decl"])}'
                    f'{lib.code(a["decl"])}' for a in x["assumptions"])
                    + lib.code("Counterfactuals.Assumption.Holds"))
                + section("Inferences", lib.code("Counterfactuals.Inference.Holds")
                          + lib.code("Counterfactuals.Follows"))
                + section("Every choice of assumptions", self.matrix())
                + section("Closest worlds and totality", lib.code(x["closestProof"]) + lib.code(x["totalityProof"]))
                + section("Files", table(["", "File"], [
                    ["Comparison", lib.file("Comparisons.Counterfactuals")],
                    ["Semantics", lib.file("Linglib.Semantics.Conditionals.VariablyStrict")],
                    ["Labels", f'<a href="{lib.base}/standing/conditionals.toml">'
                               "<code>standing/conditionals.toml</code></a>"]])))


STANDALONE = """<style>
:root[data-theme="light"] {
  --theme: #ffffff; --entry: #ffffff; --primary: #1e1e1e; --secondary: #6c6c6c; --tertiary: #d6d6d6;
  --content: #1f1f1f; --border: #eeeeee; --code-bg: #f5f5f5; color-scheme: light;
}
:root[data-theme="dark"] {
  --theme: #1d1e20; --entry: #2e2e33; --primary: #dadadb; --secondary: #9b9c9d; --tertiary: #414244;
  --content: #c4c4c5; --border: #333333; --code-bg: #37383e; color-scheme: dark;
}
</style>"""


def standalone(template, sha, repo):
    """The page without the site's menu and script, in the theme that its viewer sets."""
    css = site_shell.CSS.read_text(encoding="utf-8")
    note = (f'<footer class="footer">A draft from <a href="{repo}/tree/{sha}">{sha[:9]}</a>, '
            "not part of linglib.io</footer>")
    return (template.replace("<!--SITE_HEAD-->", f"<style>\n{css}</style>\n{STANDALONE}")
            .replace("<!--SITE_HEADER-->", "").replace("<!--SITE_FOOTER-->", note)
            .replace("<!--SITE_SCRIPT-->", ""))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="directory for index.html")
    ap.add_argument("--repo", default=site_shell.REPO, help="repository that the page links to")
    ap.add_argument("--standalone", action="store_true",
                    help="leave out the site's menu and script")
    args = ap.parse_args()

    sha = site_shell.git_commit()
    data = lean(TABLES, "--run")
    topics, similarity = data["topics"], data["counterfactuals"]
    names = {n for x in topics["exhibits"] for n in names_of(x)} | {*Counterfactuals.names_of(similarity)}
    lib = Library(names, f"{args.repo}/blob/{sha or 'main'}")
    views = [Topic(x, topics["outcomes"], lib) for x in topics["exhibits"]]
    counterfactuals = Counterfactuals(similarity, lib)

    overview = ('<p class="lead">Rival theories of one phenomenon, run on the same sentences and scenarios in Lean and '
                "set against published judgments.</p>"
                + table(["Topic", "What is at issue", "Fit every judgment", "Differences with no judgment"],
                        [v.row() for v in views], "text")
                + '<p>For counterfactuals the comparison is of assumptions: <a href="#counterfactuals">which inferences '
                  "need which assumptions about similarity</a>.</p>"
                + '<p class="note">Predictions are derived in Lean from each theory\'s model. The prose is a paraphrase '
                  "that Lean does not check. Each topic has a second view with its definitions and theorems, copied "
                  "from the Lean files. A variable that one of them does not introduce is declared earlier in its "
                  "file.</p>")
    views.append(counterfactuals)
    nav = "".join(f'<a href="#{v.id}">{esc(v.title)}</a>' for v in views)
    sections = view("overview", "overview", "Overview", overview, "") + "".join(
        view(v.id, v.id, v.title, v.body(), f'<a href="#{v.id}-lean">Definitions and theorems in Lean</a>')
        + view(f"{v.id}-lean", v.id, f"{v.title}: definitions and theorems", v.lean_body(),
               f'<a href="#{v.id}">Back to the summary</a>') for v in views)

    template = TEMPLATE.read_text(encoding="utf-8")
    page = (standalone(template, sha, args.repo) if args.standalone
            else site_shell.render(template, "../", None, sha))
    page = page.replace("<!--NAV-->", nav).replace("<!--SECTIONS-->", sections)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "index.html").write_text(page, encoding="utf-8")
    print(f"wrote {args.out / 'index.html'}")


if __name__ == "__main__":
    main()
