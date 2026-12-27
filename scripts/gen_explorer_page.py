#!/usr/bin/env python3
"""Generate the explorer, a page that sets rival theories against judgments and added assumptions.

`Comparisons/Explorer.lean` computes everything the page shows, so run `lake build Comparisons` first.
The page fetches nothing: its data is written into it.

Usage, from the repository root:

    python3 scripts/gen_explorer_page.py               # write .lake/build/doc-site/explorer/index.html
    python3 scripts/gen_explorer_page.py --out DIR     # write DIR/index.html
    python3 scripts/gen_explorer_page.py --standalone  # leave out the site's menu and script, for a
                                                       # copy that is read away from linglib.io

Dependencies: pure stdlib + `lake`.
"""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_bibliography_page as bibliography  # noqa: E402
import site_shell  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
PAGES = ROOT / "scripts" / "explorer_page"
TEMPLATE = PAGES / "template.html"
DEFAULT_OUT = ROOT / ".lake" / "build" / "doc-site" / "explorer"


def exported(module, value):
    """The JSON that `value`, of a module of `Comparisons`, computes on the built modules."""
    with tempfile.TemporaryDirectory() as tmp:
        main = Path(tmp) / "Export.lean"
        main.write_text(f"import Comparisons.{module}\n\n"
                        f"def main : IO Unit := IO.print {value}.compress\n", encoding="utf-8")
        run = subprocess.run(["lake", "env", "lean", "--run", str(main)], cwd=ROOT,
                             capture_output=True, text=True)
    if run.returncode != 0:
        sys.exit(f"FATAL: {run.stdout}{run.stderr}")
    return json.loads(run.stdout)


def surnames(fields):
    """The surnames of the authors: `A`, `A & B`, `A, B & C`, `A et al.` for more."""
    names = [bibliography.short_name(a).split(",")[0]
             for a in re.split(r"\s+and\s+", fields["author"])]
    if len(names) > 3:
        return f"{names[0]} et al."
    return " & ".join(filter(None, [", ".join(names[:-1]), names[-1]]))


def reference(entries, key):
    """How the page cites a work: short authors and year, title and address."""
    kind, fields = entries[key]
    doi, url = fields.get("doi"), fields.get("url")
    return {"cite": f"{surnames(fields)} {fields['year']}",
            "title": bibliography.tex_text(fields["title"]),
            "href": f"https://doi.org/{doi}" if doi else url or ""}


def declaration(name, base):
    """The address of a declaration at its line. Its first component names a comparison, a study, or the
    conditionals of the library, and one before the last may name a namespace within the file."""
    space, *middle, last = name.split(".")
    if space == "Conditional":
        paths = sorted((ROOT / "Linglib" / "Semantics" / "Conditionals").glob("*.lean"))
    else:
        paths = [ROOT / d / f"{space}.lean" for d in ("Comparisons", "Comparisons/Outcomes", "Studies")]
    start = re.compile(rf"namespace {re.escape(middle[-1])}$" if middle else r"(?!)")
    stated = re.compile(rf"(?:\S+ )*(?:theorem|def|abbrev|class) (?:\S+\.)?{re.escape(last)}(?![\w.'])")
    texts = [(path, path.read_text(encoding="utf-8").splitlines()) for path in paths if path.exists()]
    within = [(path, lines, i) for path, lines in texts for i, line in enumerate(lines) if start.match(line)]
    for path, lines, begin in within + [(path, lines, 0) for path, lines in texts]:
        for i, line in enumerate(lines[begin:], begin + 1):
            if stated.match(line):
                return f"{base}/{path.relative_to(ROOT)}#L{i}"
    sys.exit(f"FATAL: {name} was not found")


def references():
    """The entries of `references.bib`, as (kind, fields) by key."""
    return {key: (kind, fields) for kind, key, fields in
            bibliography.parse_bib(bibliography.BIB.read_text(encoding="utf-8"))}


def with_links(data, base):
    """Add the works and the declarations that the data names."""
    entries = references()
    works, proofs = {}, {}
    for x in data["exhibits"]:
        for item in x["theories"] + x["evidence"]:
            works.setdefault(item["key"], reference(entries, item["key"]))
        names = [x["derivation"]] + [e["proof"] for e in x["theories"] + x["evidence"] + x["results"]]
        names += [d["proof"] for a in x["additions"] for d in a["derived"]]
        for name in names:
            proofs.setdefault(name, declaration(name, base))
    return {**data, "works": works, "proofs": proofs}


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


def generate(doc, template_path, data, default_out):
    """Read the options, and write the page of a template with the data that `data` gives for the
    address of the repository's files."""
    ap = argparse.ArgumentParser(description=doc.split("\n\n")[0])
    ap.add_argument("--out", type=Path, default=default_out, help="directory for index.html")
    ap.add_argument("--repo", default=site_shell.REPO, help="repository that the page links to")
    ap.add_argument("--standalone", action="store_true",
                    help="leave out the site's menu and script")
    args = ap.parse_args()

    sha = site_shell.git_commit()
    # `<` is escaped so that no string of the data can close the script element.
    text = json.dumps(data(f"{args.repo}/blob/{sha or 'main'}"),
                      ensure_ascii=False).replace("<", "\\u003c")
    style = (PAGES / "explorer.css").read_text(encoding="utf-8")
    template = template_path.read_text(encoding="utf-8").replace(
        "<!--EXPLORER_STYLE-->", f"<style>\n{style}</style>")
    page = (standalone(template, sha, args.repo) if args.standalone
            else site_shell.render(template, "../", None, sha))
    assert page.count("/*DATA*/null") == 1
    page = page.replace("/*DATA*/null", text)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "index.html").write_text(page, encoding="utf-8")
    print(f"wrote {args.out / 'index.html'}")


def main():
    generate(__doc__, TEMPLATE, lambda base: with_links(exported("Explorer", "Explorer.json"), base),
             DEFAULT_OUT)


if __name__ == "__main__":
    main()
