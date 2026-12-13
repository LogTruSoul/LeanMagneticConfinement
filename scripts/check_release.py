"""Check a pinned Lean source set and its archived evidence without running Lean."""

from hashlib import sha256
import json
from pathlib import Path
import re

from check_axioms import check

ROOT = Path(__file__).resolve().parents[1]
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
CONFIG = {"lake-manifest.json", "lakefile.toml", "lean-toolchain"}
BLOCKED = re.compile(r"\b(sorry|sorryAx|native_decide|axiom|implemented_by|extern)\b|^\s*(?:by\s+)?admit\b", re.M)


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def verify_files(root, manifest):
    files = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        file = root / name
        require(name not in files and file.resolve().is_relative_to(root.resolve())
                and not file.is_symlink() and file.is_file(), name)
        require(digest(file) == expected, "Digest mismatch: " + name)
        files[name] = expected
    require(files, "Empty input manifest")
    return files


def validate(root, sources, declarations, package):
    files = verify_files(root, root / "verification/source.sha256")
    lean = list(root.glob("*.lean"))
    for name in ("GarrenBoozer", "MagneticConfinement"):
        lean.extend((root / name).rglob("*.lean"))
    names = {f.relative_to(root).as_posix() for f in lean}
    require(len(names) == sources and set(files) == names | CONFIG, "Lean source set changed")
    for f in lean:
        require(not BLOCKED.search(f.read_text(encoding="utf-8-sig")), "Review proof input: " + f.name)
    require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0", "Lean version")
    cfg = (root / "lakefile.toml").read_text(encoding="utf-8")
    lock = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    require(lock["name"] == package and cfg.startswith(f'name = "{package}"\nversion = "0.1.0"\n'),
            "Package identity")
    packages = {p["name"]: p for p in lock["packages"]}
    require(packages["mathlib"]["rev"] == MATHLIB, "Mathlib version")
    for p in packages.values():
        if p["type"] == "git":
            require(re.fullmatch(r"[a-f0-9]{40}", p["rev"]), p["name"])
        else:
            require(p["type"] == "path" and p["name"] == "magnetic_confinement"
                    and package == "garren_boozer_paper", p["name"])
    roots = {f[:-5].replace("/", ".") for f in names if f.startswith("GarrenBoozer/")}
    owned = set(re.findall(r'^  "(GarrenBoozer\.[^"]+)",?$', cfg, re.M))
    require(owned == roots, "Lake module list differs from canonical sources")
    obs = check(root / "verification/axioms.txt", root / "Audit.lean")
    require(len(obs) == declarations, "Audit length changed")
    print(f"{package}: {sources} Lean files, {len(owned)} canonical modules, "
          f"{len(obs)} recorded axiom sets checked.")
    return obs, owned, packages


def library(root):
    result = validate(root, 214, 26, "magnetic_confinement")
    cfg = (root / "lakefile.toml").read_text(encoding="utf-8")
    require(cfg.count("[[require]]") == 1 and 'name = "mathlib"' in cfg and f'rev = "{MATHLIB}"' in cfg,
            "Expected Mathlib as the sole direct dependency")
    return result


if __name__ == "__main__":
    library(ROOT)
