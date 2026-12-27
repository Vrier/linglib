#!/usr/bin/env python3
"""Generate the explorer, a page of `Comparisons/` with one view for each phenomenon.

A view gives the definitions of the theories and the statements of the theorems as the Lean files write
them, the table of predictions, how each reported judgment stands to each theory, and the axioms that
the theorems rest on. `Comparisons/Explorer.lean` and `Comparisons/CounterfactualsExplorer.lean` compute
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


OUTCOMES = {"true": ("T", "true"), "false": ("F", "false"), "both": ("T, F", "both"),
            "gap": ("–", "gap")}


def outcome(text):
    """An outcome as a cell: `T`, `F`, both or neither, with `#` where a presupposition fails."""
    short, kind = OUTCOMES[text.split()[0]]
    fails = text.endswith("failure")
    return ("#" if fails and short == "–" else f"{short} #" if fails else short), \
        f"v {kind}{' failure' if fails else ''}"


FIT = {"fits": ("✓", "v fits"), "clashes": ("✗", "v clashes"), "silent": ("not derived", "v note")}


def fit(f):
    return FIT[f] if isinstance(f, str) else ("depends", "v note")


def section(title, body):
    return f"<h3>{title}</h3>\n{body}\n"


def with_contents(id, body):
    """A view with an address for each of its sections and a line of links to them."""
    links = []

    def mark(m):
        links.append(f'<a href="#{id}-{len(links) + 1}">{m[1]}</a>')
        return f'<h3 id="{id}-{len(links)}">{m[1]}</h3>'
    body = re.sub(r"<h3>(.*?)</h3>", mark, body)
    return f'<nav class="contents" aria-label="Sections">{"".join(links)}</nav>{body}'


def names_of(x):
    return ([x["derivation"], *x["scenarios"]] + [n for t in x["theories"] for n in t["definitions"]]
            + [q["proof"] for q in x["theories"] + x["evidence"] + x["results"]]
            + [d["proof"] for a in x["additions"] for d in a["derived"]])


class Topic:
    """The view of one comparison of theories."""

    def __init__(self, x, outcomes, lib):
        self.x, self.outcomes, self.lib = x, outcomes, lib
        self.id, self.title = x["id"], x["title"]
        self.names = [esc(t["name"]) for t in x["theories"]]
        self.cases = [(i, c, s) for i, q in enumerate(x["sentences"], 1)
                      for c, s in zip(q["cases"], q["scenarios"])]
        self.plain = [v[0] for v in x["variants"]]

    def label(self, c):
        i, _, s = next(q for q in self.cases if q[1] == c)
        return f"({i}) {esc(s)}" if len(self.x["sentences"]) > 1 else esc(s)

    def out(self, t, c):
        return self.plain[t]["out"][c]

    def theories(self):
        blocks = []
        for t in self.x["theories"]:
            rows = "".join(f"<dt>{esc(a)}</dt><dd>{prose(b)}</dd>" for a, b in t["conditions"])
            blocks.append(f'<h4>{esc(t["name"])} <span class="note">{self.lib.cite(t["key"])}</span></h4>'
                          f'<p>{prose(t["source"][0].upper() + t["source"][1:])}.</p><dl>{rows}</dl>'
                          + "".join(self.lib.code(n) for n in t["definitions"])
                          + self.lib.code(t["proof"]))
        return "".join(blocks)

    def predictions(self):
        rows = []
        for i, q in enumerate(self.x["sentences"], 1):
            for c, s in zip(q["cases"], q["scenarios"]):
                differ = len({self.out(t, c) for t in range(len(self.names))}) > 1
                rows.append([self.label(c), *(outcome(self.outcomes[self.out(t, c)])
                                              for t in range(len(self.names))),
                             "yes" if differ else ""])
        return (table(["Case", *self.names, "Differ"], rows)
                + '<p class="note">T true, F false, – neither, # presupposition failure.</p>'
                + self.lib.code(self.x["derivation"]))

    def judgments(self):
        rows = []
        for i, e in enumerate(self.x["evidence"]):
            rows.append([f'J{i + 1}. <i>{esc(e["sentence"])}</i><div class="note">{self.lib.cite(e["key"], e["place"])}</div>',
                         prose(e["report"]),
                         f'{prose(e["bearing"])}<div>{self.lib.name(e["proof"], short=True)}</div>',
                         *(fit(v["fit"][i]) for v in self.plain)])
        notes = [f'{self.names[t]} fits J{i + 1} only if {esc(v["fit"][i]["onlyIf"])}.'
                 for i, e in enumerate(self.x["evidence"]) for t, v in enumerate(self.plain)
                 if isinstance(v["fit"][i], dict)]
        return (table(["Sentence", "Reported", "What fitting it takes", *self.names], rows, "wide-text")
                + "".join(f'<p class="note">{n}</p>' for n in notes))

    def separations(self):
        """For each two theories, the cases in which they differ."""
        judged = {c for e in self.x["evidence"] for c in e["cases"]}
        rows = []
        for a, b in combinations(range(len(self.names)), 2):
            cases = [c for _, c, _ in self.cases if self.out(a, c) != self.out(b, c)]
            show = lambda cs: "; ".join(self.label(c) for c in cs) or "none"  # noqa: E731
            rows.append([f"{self.names[a]} / {self.names[b]}", show([c for c in cases if c in judged]),
                         show([c for c in cases if c not in judged])])
        return table(["Theories", "They differ on, with a judgment above", "They differ on, with no judgment in Linglib"], rows)

    def additions(self):
        rows = []
        for i, a in enumerate(self.x["additions"]):
            for t, vs in enumerate(self.x["variants"]):
                v = next((v for v in vs if v["add"] == [i]), None)
                if not v:
                    continue
                changed = [f"{self.label(c)}: {outcome(self.outcomes[self.out(t, c)])[0]} to "
                           f"{outcome(self.outcomes[v['out'][c]])[0]}"
                           for _, c, _ in self.cases if v["out"][c] != self.out(t, c)]
                word = lambda f: fit(f)[0]  # noqa: E731
                fits = [f"J{j}: {word(old)} to {word(new)}" for j, (old, new) in
                        enumerate(zip(self.plain[t]["fit"], v["fit"]), 1) if old != new]
                proof = next((d["proof"] for d in a["derived"] if d["theory"] == t), None)
                if not (changed or fits or proof):
                    continue
                rows.append([f'{esc(a["name"])}<div class="note">{prose(a["source"])}</div>', self.names[t],
                             "<br>".join(changed) or "nothing", "<br>".join(fits) or "nothing",
                             self.lib.name(proof, short=True) if proof else "computed on the table only"])
        return table(["Assumption", "Added to", "Outcomes that change", "Judgments that change",
                      "In the theory's own model"], rows, "wide-text") \
            + '<p class="note">An assumption that changes nothing for a theory is listed only if that is proved of its model.</p>'

    def files(self):
        rows = [["Comparison", self.lib.file(self.x["file"].removesuffix(".lean").replace("/", ".")), ""]]
        for t in self.x["theories"]:
            modules = dict.fromkeys(self.lib.decls[n]["module"] for n in t["definitions"] + [t["proof"]])
            rows.append([esc(t["name"]), "<br>".join(self.lib.file(m) for m in modules
                                                     if m.replace(".", "/") + ".lean" != self.x["file"])
                         or "stated in the comparison", self.lib.signed(t["key"])])
        return table(["", "File", "Signed off against the paper"], rows)

    def body(self):
        x, lib = self.x, self.lib
        proved = {*(q["proof"] for q in x["theories"] + x["evidence"] + x["results"]), x["derivation"],
                  x["scenarios"][1]}
        items = lambda xs: "<ul>" + "".join(f"<li>{prose(i)}</li>" for i in xs) + "</ul>"  # noqa: E731
        sentences = "<ol>" + "".join(
            f'<li><i>{esc(q["text"])}</i>{f" {esc(q["form"])}" if q["form"] else ""}</li>'
            for q in x["sentences"]) + "</ol>"
        return (f'<p>{prose(x["issue"])}</p><p class="note">{lib.axioms(sorted(proved))}</p>'
                + section("Predictions", sentences + self.predictions())
                + section("Judgments", self.judgments())
                + section("Where the theories differ", self.separations())
                + section("Theories", self.theories())
                + section("Scenarios", "".join(lib.code(n) for n in x["scenarios"]))
                + (section("Added assumptions", self.additions()) if x["additions"] else "")
                + section("Further theorems", "".join(
                    f'<p>{prose(r["text"])}</p>{lib.code(r["proof"])}' for r in x["results"]))
                + section("Assumed by the comparison", items(x["assumed"]))
                + section("Not covered", items(x["missing"]))
                + section("Files", self.files()))

    def row(self):
        fits = [n for n, v in zip(self.names, self.plain) if all(f == "fits" for f in v["fit"])]
        open_ = sum(len({self.out(t, c) for t in range(len(self.names))}) > 1
                    and not any(c in e["cases"] for e in self.x["evidence"]) for _, c, _ in self.cases)
        return [f'<a href="#{self.id}">{esc(self.title)}</a>', "; ".join(self.names),
                str(len(self.cases)), str(len(self.x["evidence"])),
                "; ".join(fits) or "none", str(open_)]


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
                + self.lib.code("Counterfactuals.Follows") + self.lib.code(self.x["centeringProof"]))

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
                  "<i>if this line were over an inch long</i>, where every length over an inch has a closer one.</p>"
                + self.lib.code(self.x["closestProof"]))

    def label(self, decl):
        """What the surveys say of a definition or assumption, from `standing/`."""
        i, cite = self.standing[decl], self.lib.cite
        parts = [f'{esc(i["label"].capitalize())}{"" if "rfc" in i else " (proposed)"}.']
        parts += [f"{word} by {listed([cite(k) for k in i[key]])}."
                  for word, key in (("Accepted", "accept"), ("Rejected", "reject")) if i.get(key)]
        surveys = "".join(f'<li>{cite(q["key"], q["at"])}: {prose(q["says"])}</li>' for q in i.get("survey", []))
        return (f'<p>{prose(i["says"])}</p><p>{" ".join(parts)} {prose(i.get("notes", ""))}</p>'
                f'<ul class="note">{surveys}</ul>')

    def body(self):
        lib, x = self.lib, self.x
        proofs = [x[k] for k in ("proof", "closestProof", "centeringProof", "totalityProof")]
        examples = [[esc(p["name"]), prose(p["example"]), lib.cite(p["key"]) if p["key"] else ""]
                    for p in x["inferences"] if p["example"]]
        return ("<p>Which inferences with <i>would</i>-counterfactuals each choice of assumptions about similarity "
                f'makes valid.</p><p class="note">{lib.axioms(proofs)}</p>'
                + section("Assumptions and inferences", self.matrix())
                + section("Countermodels", self.countermodels())
                + section("Examples", table(["Inference", "Example", "Source"], examples, "wide-text"))
                + section("Semantics", "".join(self.label(d) + lib.code(d) for d in CLAUSES)
                          + lib.code("Counterfactuals.would"))
                + section("Assumptions", "".join(
                    f'<h4>{esc(a["name"])}</h4><p>{prose(a["condition"])}</p>{self.label(a["decl"])}{lib.code(a["decl"])}'
                    for a in x["assumptions"]) + lib.code("Counterfactuals.Assumption.Holds"))
                + section("Inferences", lib.code("Counterfactuals.Inference.Holds"))
                + section("Assumed throughout", "<ul><li>Closeness ranks any two worlds, possibly as equally close. "
                          "If it did not, rational strengthening could fail.</li><li>Every world is accessible from "
                          "every other.</li><li><i>Might</i> is the dual of <i>would</i>.</li></ul>"
                          + lib.code(x["totalityProof"]))
                + section("Files", table(["", "File"], [
                    ["Comparison", lib.file("Comparisons.Counterfactuals")],
                    ["Semantics", lib.file("Linglib.Semantics.Conditionals.VariablyStrict")],
                    ["Labels", f'<a href="{lib.base}/standing/conditionals.toml"><code>standing/conditionals.toml</code></a>']])))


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

    overview = table(["Topic", "Theories", "Cases", "Judgments", "Fit all of them", "Differ, no judgment"],
                     [v.row() for v in views])
    x = similarity
    overview += (f'<p><a href="#counterfactuals">Counterfactuals</a> compares {len(x["assumptions"])} assumptions about '
                 f'similarity by {len(x["inferences"])} inferences.</p>'
                 '<p class="note">Definitions and statements are copied from the Lean files. A variable that one does '
                 'not introduce is declared earlier in its file, which its name links to. Prose beside them is a '
                 'paraphrase that Lean does not check.</p>')
    views.append(counterfactuals)
    nav = "".join(f'<a href="#{v.id}">{esc(v.title)}</a>' for v in views)
    sections = f'<section id="overview"><h2>Overview</h2>{overview}</section>' + "".join(
        f'<section id="{v.id}"><h2>{esc(v.title)}</h2>{with_contents(v.id, v.body())}</section>' for v in views)

    template = TEMPLATE.read_text(encoding="utf-8")
    page = (standalone(template, sha, args.repo) if args.standalone
            else site_shell.render(template, "../", None, sha))
    page = page.replace("<!--NAV-->", nav).replace("<!--SECTIONS-->", sections)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "index.html").write_text(page, encoding="utf-8")
    print(f"wrote {args.out / 'index.html'}")


if __name__ == "__main__":
    main()
