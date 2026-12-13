"""Build the locked project, check examples and compare every axiom set."""

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]


def verify(root, dependency=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--allow-existing-build", action="store_true", help="Allow incremental project builds")
    parser.add_argument("--fetch-cache", action="store_true", help="Prefetch public Mathlib artifacts for imports")
    args = parser.parse_args()
    library = dependency or root
    if not args.allow_existing_build:
        for path in {root, library}:
            if (path / ".lake/build").exists():
                parser.error("Use a fresh checkout or pass --allow-existing-build.")
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1", MATHLIB_NO_CACHE_ON_UPDATE="1")
    env.setdefault("LEAN_NUM_THREADS", "1")
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    output = root / "local-verification" / stamp
    output.mkdir(parents=True)
    print(f"Logs in {output.relative_to(root)}", flush=True)
    steps = []

    def run(name, *command):
        path = output / (name + ".log")
        start = time.monotonic()
        print(f"Running {name}", flush=True)
        with path.open("wb") as out:
            proc = subprocess.run(command, cwd=root, stdout=out, stderr=subprocess.STDOUT, env=env)
        dt = round(time.monotonic() - start, 2)
        steps.append({"step": name, "exit": proc.returncode, "seconds": dt})
        (output / "steps.json").write_text(json.dumps(steps, indent=2) + "\n", encoding="utf-8")
        content = path.read_text(encoding="utf-8-sig", errors="replace")
        if proc.returncode:
            print(content[-2500:], file=sys.stderr)
            raise SystemExit(proc.returncode)
        if name != "axioms" and name != "cache":
            print(content.strip()[-550:], flush=True)
        return content

    run("inputs", sys.executable, "-B", "scripts/check_release.py")
    version = run("version", "lake", "env", "lean", "--version")
    if "version 4.36.0," not in version or "611c117" not in version:
        raise SystemExit("Wrong Lean binary. Use lean-toolchain.")
    if args.fetch_cache:
        roots = ["."] if dependency is None else [".", str(dependency)]
        run("cache", sys.executable, str(library / "scripts/cache_imports.py"), *roots)
    targets = ["MagneticConfinement"] if dependency is None else ["MainTheorems"]
    run("build", "lake", "--fail-fast", "build", *targets)
    if dependency is None:
        run("examples", "lake", "env", "lean", "Examples.lean")
        run("axioms", "lake", "env", "lean", "Audit.lean")
    else:
        run("axioms", "lake", "lean", "Audit.lean")
    run("axiom-check", sys.executable, str(library / "scripts/check_axioms.py"),
        str(output / "axioms.log"), "--audit", "Audit.lean", "--compare", "verification/axioms.txt")
    run("inputs-after", sys.executable, "-B", "scripts/check_release.py")
    print("Verification passed.", flush=True)


if __name__ == "__main__":
    verify(ROOT)
