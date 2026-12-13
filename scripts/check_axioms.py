"""Read Lean's transitive axiom reports and require exact declaration coverage."""

import argparse
from collections import Counter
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
    if not requested:
        raise ValueError(f"{audit.name}: no requests")
    text = report.read_text(encoding="utf-8-sig")
    if re.search(r"\berror:|\bsorryAx\b|\bdeclaration uses .sorry.", text):
        raise ValueError(f"Lean diagnostic in {report.name}")
    observed = {}
    results = ENTRY.findall(text)
    if Counter(requested) != Counter(name for name, _ in results):
        raise ValueError("Axiom report names or multiplicities differ from the audit input")
    for name, axioms in results:
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        if name in observed and observed[name] != used:
            raise ValueError(f"Conflicting axiom reports for {name}")
        if used - STANDARD:
            raise ValueError(f"Unapproved axioms for {name}: {sorted(used - STANDARD)}")
        observed[name] = used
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
