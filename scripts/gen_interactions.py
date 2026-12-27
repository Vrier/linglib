#!/usr/bin/env python3
"""Report what happens when theories are combined with added assumptions and data.

A file `Comparisons/<Name>.lean` that defines `<Name>.interactions : Interaction ..` (see
`Linglib/Semantics/Outcome/Interaction.lean`) gets a report `Comparisons/reports/<Name>.md`: which
suggested assumptions change nothing, which turn one theory into another, and which decide whether a
theory fits the experiment. The search is run by Lean on the built module, so run
`lake build Comparisons` first.

    python3 scripts/gen_interactions.py              # write every report
    python3 scripts/gen_interactions.py --check      # exit 1 if a report is out of date

Dependencies: pure stdlib + `lake`.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCES = ROOT / "Comparisons"
REPORTS = SOURCES / "reports"
INPUT = re.compile(r"^def interactions : Interaction\b", re.M)


def title(name: str) -> str:
    return "Interactions: " + re.sub(r"(?<=[a-z])(?=[A-Z])", " ", name).lower()


def render(name: str) -> str:
    with tempfile.TemporaryDirectory() as tmp:
        main = Path(tmp) / "Report.lean"
        main.write_text(f"import Comparisons.{name}\n\n"
                        f"def main : IO Unit := IO.print ({name}.interactions.report "
                        f'"{title(name)}")\n', encoding="utf-8")
        run = subprocess.run(["lake", "env", "lean", "--run", str(main)], cwd=ROOT,
                             capture_output=True, text=True)
    if run.returncode != 0:
        sys.exit(f"FATAL: {name}: {run.stdout}{run.stderr}")
    return run.stdout.rstrip("\n") + "\n"


def main() -> None:
    check = "--check" in sys.argv[1:]
    names = sorted(p.stem for p in SOURCES.glob("*.lean")
                   if INPUT.search(p.read_text(encoding="utf-8")))
    ok = True
    for name in names:
        target, text = REPORTS / f"{name}.md", render(name)
        rel = target.relative_to(ROOT)
        if target.exists() and target.read_text(encoding="utf-8") == text:
            print(f"{rel} in sync")
        elif check:
            print(f"DRIFT: {rel}; run python3 scripts/gen_interactions.py", file=sys.stderr)
            ok = False
        else:
            REPORTS.mkdir(exist_ok=True)
            target.write_text(text, encoding="utf-8")
            print(f"{rel} written")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
