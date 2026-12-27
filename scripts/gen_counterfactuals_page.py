#!/usr/bin/env python3
"""Generate a page on which assumptions about similarity bring which inferences for counterfactuals.

`Comparisons/CounterfactualsExplorer.lean` computes the table and the models, so run
`lake build Comparisons` first. Who holds which assumption is read from `standing/conditionals.toml`.

Usage, from the repository root:

    python3 scripts/gen_counterfactuals_page.py               # write .lake/build/doc-site/counterfactuals/
    python3 scripts/gen_counterfactuals_page.py --out DIR     # write DIR/index.html
    python3 scripts/gen_counterfactuals_page.py --standalone  # leave out the site's menu and script

Dependencies: pure stdlib + `lake`.
"""

import sys
import tomllib
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_explorer_page as explorer  # noqa: E402

STANDING = explorer.ROOT / "standing" / "conditionals.toml"
CLAUSES = ("Conditional.variablyStrictImp", "Conditional.might")
FIELDS = ("label", "accept", "reject", "case", "notes", "survey", "rfc")


def data(base):
    """The export of Lean with the standing of each assumption and the addresses of what it names."""
    out = explorer.exported("CounterfactualsExplorer", "Counterfactuals.json")
    with STANDING.open("rb") as f:
        items = {item["decl"]: item for item in tomllib.load(f)["item"]}
    entries = explorer.references()
    keys = {i["key"] for i in out["inferences"] if i["key"]}
    names = {out[k] for k in ("proof", "closestProof", "centeringProof", "totalityProof")}
    out["clauses"] = [{"decl": d} for d in CLAUSES]
    for a in out["assumptions"] + out["clauses"]:
        item = items[a["decl"]]
        a["says"] = " ".join(item["says"].split())
        a["standing"] = {k: item[k] for k in FIELDS if k in item}
        names.add(a["decl"])
        keys |= {*item.get("accept", []), *item.get("reject", []),
                 *(s["key"] for s in item.get("survey", []))}
    return {**out, "works": {k: explorer.reference(entries, k) for k in sorted(keys)},
            "proofs": {n: explorer.declaration(n, base) for n in sorted(names)}}


if __name__ == "__main__":
    explorer.generate(__doc__, explorer.PAGES / "counterfactuals.html", data,
                      explorer.ROOT / ".lake" / "build" / "doc-site" / "counterfactuals")
