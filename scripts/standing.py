#!/usr/bin/env python3
"""The standing of definitions and assumptions, and what follows from the ones you accept.

A file `standing/<area>.toml` labels definitions and assumptions of the library as standard or
contested, with the evidence for the label (see `standing/README.md`). The file does not say what an
assumption brings. `lake exe standing` reads that from the theorems that state it.

    python3 scripts/standing.py check  [AREA ...]            # validate the files; needs a build
    python3 scripts/standing.py show   AREA                  # the labels and evidence, as Markdown
    python3 scripts/standing.py assume AREA [NAME ...]       # what follows if you accept NAME ...
    python3 scripts/standing.py assume AREA NAME ... --about DEF   # only theorems about DEF

A NAME is an item's declaration, or its last component. With no NAME, `assume` lists what holds with
none of the area's assumptions.
"""

import argparse
import json
import re
import subprocess
import sys
import textwrap
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STANDING = ROOT / "standing"
CHECKS = ROOT / "checks"
LIBRARIES = ["Linglib", "Studies"]
KINDS = {"definition", "assumption"}
LABELS = {"standard", "contested"}
FIELDS = {"decl", "kind", "label", "says", "survey", "accept", "reject", "rivals", "separated_by",
          "case", "notes", "rfc"}
SURVEY_FIELDS = {"key", "at", "says"}


def load(areas=None):
    """The files of `standing/`, keyed by area."""
    files = {}
    for path in sorted(STANDING.glob("*.toml")):
        with path.open("rb") as f:
            data = tomllib.load(f)
        if data.get("area") != path.stem:
            sys.exit(f"{path}: `area = {data.get('area')!r}` does not match the file name")
        files[path.stem] = data
    unknown = set(areas or []) - files.keys()
    if unknown:
        sys.exit(f"no file in standing/ for: {', '.join(sorted(unknown))}")
    return {a: files[a] for a in areas} if areas else files


def last(name):
    return name.split(".")[-1]


def one_line(text):
    return " ".join(text.split())


def bib_keys():
    bib = (ROOT / "references.bib").read_text(encoding="utf-8")
    return {m.group(1).strip() for m in re.finditer(r"@\w+\s*\{([^,\s]+),", bib)}


def validate(files):
    """What is wrong with the files, apart from names that Lean does not find."""
    keys = bib_keys()
    problems = []
    for area, data in files.items():
        seen = set()
        for item in data.get("item", []):
            name = item.get("decl", "?")
            at = f"{area}/{name}"

            def problem(text):
                problems.append(f"{at}: {text}")

            if name in seen:
                problem("labelled twice")
            seen.add(name)
            for field in sorted(item.keys() - FIELDS):
                problem(f"unknown field `{field}`")
            if item.get("kind") not in KINDS:
                problem(f"kind {item.get('kind')!r} is not one of {sorted(KINDS)}")
            if item.get("label") not in LABELS:
                problem(f"label {item.get('label')!r} is not one of {sorted(LABELS)}")
            if not item.get("says", "").strip():
                problem("no `says`, stating it in words")
            surveys = item.get("survey", [])
            for s in surveys:
                if s.keys() != SURVEY_FIELDS or not all(str(v).strip() for v in s.values()):
                    problem(f"a survey needs {sorted(SURVEY_FIELDS)} and nothing else")
            cited = [s.get("key") for s in surveys]
            for key in [*cited, *item.get("accept", []), *item.get("reject", [])]:
                if key not in keys:
                    problem(f"{key} is not in references.bib")
            if item.get("label") == "standard" and len(set(cited)) < 2:
                problem("`standard` needs two surveys that present it so")
            if item.get("label") == "contested":
                for field in ("accept", "reject", "separated_by"):
                    if not item.get(field):
                        problem(f"`contested` needs `{field}`")
            rfc = str(item.get("rfc", "https://"))
            if not (rfc.startswith("https://") or (ROOT / rfc).is_file()):
                problem("`rfc` is neither an address nor a file of the repository")
    return problems


def read_lean(files, build):
    """The output of `lake exe standing` for every declaration that the files name."""
    items = {i["decl"] for d in files.values() for i in d["item"]}
    others = {n for d in files.values() for i in d["item"]
              for n in [*i.get("separated_by", []), *i.get("rivals", [])]}
    if not items:
        return {"roots": {}, "theorems": []}
    # The modules whose source names one of the declarations, and its namespace, since a name such
    # as `might` is also an ordinary word. What they import is read with them.
    names = [[re.compile(rf"\b{re.escape(part)}\b") for part in n.split(".")[-2:]]
             for n in items | others]

    def states(text):
        return any(all(part.search(text) for part in name) for name in names)

    modules = sorted(
        ".".join(path.relative_to(ROOT).with_suffix("").parts)
        for lib in LIBRARIES for path in (ROOT / lib).rglob("*.lean")
        if states(path.read_text(encoding="utf-8")))
    if build:
        run = subprocess.run(["lake", "build", "standing", *modules], cwd=ROOT,
                             capture_output=True, text=True)
        if run.returncode:
            sys.exit("the build failed:\n" + run.stdout[-3000:] + run.stderr[-3000:])
    run = subprocess.run(["lake", "exe", "standing", *modules, "--", *sorted(items | others)],
                         cwd=ROOT, capture_output=True, text=True)
    if run.returncode:
        sys.exit("`lake exe standing` failed:\n" + run.stderr[-3000:])
    return json.loads(run.stdout)


def name_problems(files, data):
    """The names that do not resolve, and the separating results that are not theorems."""
    problems = []
    for area, d in files.items():
        for item in d["item"]:
            for n in [item["decl"], *item.get("rivals", [])]:
                if not data["roots"][n]["found"]:
                    problems.append(f"{area}/{item['decl']}: no declaration {n}")
            for n in item.get("separated_by", []):
                if not data["roots"][n]["theorem"]:
                    problems.append(f"{area}/{item['decl']}: {n} is not a theorem")
    return problems


def faithfulness(decl):
    """The items of `checks/` that state a declaration. Whether each is signed is for
    `checks.py status` to say, since a sign-off can be stale."""
    found = []
    for path in sorted(CHECKS.glob("*.toml")):
        with path.open("rb") as f:
            data = tomllib.load(f)
        found += [f"{data['source']}/{i['id']}" for i in data.get("item", [])
                  if "source" in data and decl in i.get("decls", [])]
    return found


def entailed(chosen, assumptions, theorems):
    """The assumptions that the chosen ones bring with them, each with the theorem that says so: one
    whose conclusion is the assumption and whose only hypotheses are assumptions already held."""
    held = {n: None for n in chosen}
    changed = True
    while changed:
        changed = False
        for t in theorems:
            if (t["gives"] in assumptions and t["gives"] not in held and t["given"]
                    and not t["other"] and set(t["given"]) <= held.keys()):
                held[t["gives"]] = t["name"]
                changed = True
    return held


def cmd_check(args):
    files = load(args.areas)
    problems = validate(files)
    if not problems:
        problems = name_problems(files, read_lean(files, build=not args.no_build))
    for p in problems:
        print(f"error: {p}", file=sys.stderr)
    if problems:
        sys.exit(1)
    for area, data in files.items():
        items = data["item"]
        accepted = sum("rfc" in i for i in items)
        print(f"{area}: {len(items)} labels, {accepted} accepted, {len(items) - accepted} proposed")


def cmd_show(args):
    data = load([args.area])[args.area]
    print(f"# {data['title']}\n")
    for item in data["item"]:
        status = f"accepted in {item['rfc']}" if "rfc" in item else "proposed, not yet accepted"
        print(f"## `{item['decl']}`\n")
        print(f"**{item['label'].capitalize()}** {item['kind']} ({status}). "
              f"{one_line(item['says'])}\n")
        for field, title in (("accept", "Accepted by"), ("reject", "Rejected by")):
            if item.get(field):
                print(f"- {title}: " + ", ".join(f"[{k}]" for k in item[field]))
        if item.get("rivals"):
            print("- Rivals: " + ", ".join(f"`{n}`" for n in item["rivals"]))
        if item.get("separated_by"):
            print("- Separated by: " + ", ".join(f"`{n}`" for n in item["separated_by"]))
        if item.get("case"):
            print(f"- Case: {one_line(item['case'])}")
        for s in item.get("survey", []):
            print(f"- [{s['key']}] {s['at']}: {one_line(s['says'])}")
        records = faithfulness(item["decl"])
        print("- Faithful to its source: " + (
            f"see `scripts/checks.py status` for {', '.join(records)}" if records
            else "no record in `checks/`"))
        if item.get("notes"):
            print(f"\n{one_line(item['notes'])}")
        print()


def cmd_assume(args):
    files = load([args.area])
    problems = validate(files)
    if problems:
        sys.exit("\n".join(problems))
    items = {i["decl"]: i for i in files[args.area]["item"]}
    assumptions = {n for n, i in items.items() if i["kind"] == "assumption"}

    def resolve(name, among):
        found = [n for n in among if name in (n, last(n))]
        if len(found) != 1:
            sys.exit(f"{name} is not one of: {', '.join(sorted(map(last, among)))}")
        return found[0]

    chosen = [resolve(n, assumptions) for n in args.names]
    about = resolve(args.about, items.keys() - assumptions) if args.about else None
    data = read_lean(files, build=not args.no_build)
    problems = name_problems(files, data)
    if problems:
        sys.exit("\n".join(problems))
    theorems = sorted((t for t in data["theorems"]), key=lambda t: (t["module"], t["name"]))
    held = entailed(chosen, assumptions, theorems)

    if chosen:
        print("Accepting " + ", ".join(f"{last(n)} ({items[n]['label']})" for n in chosen))
        for n, why in held.items():
            if why:
                print(f"  brings {last(n)} ({items[n]['label']}), by {why}")
    else:
        print("Accepting none of the assumptions")
    left = sorted(assumptions - held.keys())
    if left:
        print("Leaving open " + ", ".join(f"{last(n)} ({items[n]['label']})" for n in left))

    if about:
        theorems = [t for t in theorems if about in t["mentions"]]
    amounts = [t for t in theorems if set(t["iff"]) & set(chosen) and set(t["given"]) <= held.keys()]
    named = {t["name"] for t in amounts}
    if chosen:
        follows = [t for t in theorems if t["given"] and set(t["given"]) <= held.keys()
                   and t["name"] not in named]
    else:
        follows = [t for t in theorems
                   if not t["given"] and not set(t["mentions"]) & assumptions]

    def section(title, ts):
        print(f"\n{title} ({len(ts)})")
        for t in ts:
            print(f"\n  {t['name']}  [{t['module']}]")
            if t["doc"]:
                print(textwrap.fill(one_line(t["doc"]), 98, initial_indent="    ",
                                    subsequent_indent="    "))
            if t["given"]:
                print("    uses " + ", ".join(map(last, t["given"])))
            if t["other"]:
                print("    also needs " + "; ".join(map(one_line, t["other"])))
            print("    " + t["signature"].replace("\n", "\n    "))

    if chosen:
        section("What the assumption amounts to", amounts)
    section("What follows" if chosen else "What holds without them", follows)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(required=True)
    p = sub.add_parser("check")
    p.add_argument("areas", nargs="*")
    p.add_argument("--no-build", action="store_true", help="the modules are already built")
    p.set_defaults(run=cmd_check)
    p = sub.add_parser("show")
    p.add_argument("area")
    p.set_defaults(run=cmd_show)
    p = sub.add_parser("assume")
    p.add_argument("area")
    p.add_argument("names", nargs="*")
    p.add_argument("--about", help="a labelled definition")
    p.add_argument("--no-build", action="store_true", help="the modules are already built")
    p.set_defaults(run=cmd_assume)
    args = parser.parse_args()
    args.run(args)


if __name__ == "__main__":
    main()
