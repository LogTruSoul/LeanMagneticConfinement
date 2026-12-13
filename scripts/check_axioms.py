"""Read Lean's transitive axiom reports and require exact declaration coverage."""

import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ENTRY = re.compile(
    r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.MULTILINE,
)


def check(report, audit):
    requested = re.findall(r"^#print axioms ([^\s]+)", audit.read_text(encoding="utf-8-sig"), re.M)
    if not requested or len(requested) != len(set(requested)):
        raise ValueError(f"{audit.name}: empty or duplicate requests")
    text = report.read_text(encoding="utf-8-sig")
    if re.search(r"\berror:|\bsorryAx\b|\bdeclaration uses .sorry.", text):
        raise ValueError(f"Lean diagnostic in {report.name}")
    observed = {}
    for name, axioms in ENTRY.findall(text):
        if name in observed:
            raise ValueError(f"Duplicate axiom report for {name}")
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        if used - STANDARD:
            raise ValueError(f"Unapproved axioms for {name}: {sorted(used - STANDARD)}")
        observed[name] = used
    diff = set(requested) ^ set(observed)
    if diff:
        raise ValueError(f"Unexpected or missing declarations: {sorted(diff)[:8]}")
    return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--audit", type=Path, default=ROOT / "Audit.lean")
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    actual = check(args.report, args.audit)
    if args.compare and check(args.compare, args.audit) != actual:
        raise SystemExit("Transitive axiom sets differ from the reference.")
    print(f"Checked {len(actual)} declarations. Axioms used: "
          f"{', '.join(sorted(set().union(*actual.values()))) or 'none'}.")


if __name__ == "__main__":
    main()
