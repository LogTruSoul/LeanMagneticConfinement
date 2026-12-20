# Checking the library

Release `v0.1.0+apache.1` contains 214 Lean source files. They comprise 204 canonical modules, seven thematic entry points, the umbrella import, one example file and the audit. [The input manifest](verification/source.sha256) also fixes three build files. They match the files in `anc/lean/03_Lean_Infrastructure` of the companion manuscript. The code retains the original byte sequences, including the line endings used for the source hashes.

## Independent run

Use the supplied Lake manifest and Lean 4.36.0. An empty project build directory is the default. The first run needs access to the pinned dependencies or compatible local copies. Set `LEAN_NUM_THREADS` to override the default of one worker.

```sh
python3 -B scripts/check_release.py
python3 -B scripts/verify.py --fetch-cache
```

The first command checks the recorded evidence without invoking Lean. The second runs the preflight again, checks the compiler, builds `MagneticConfinement`, runs `lake env lean Examples.lean` and evaluates `lake env lean Audit.lean`. It compares results by declaration name and axiom set against [the archived output](verification/axioms.txt), then rechecks the inputs. Logs and step times are written under `local-verification/`. To recheck an existing build, pass `--allow-existing-build`. Use a fresh checkout for a cold project run.

The audit lists [26 declarations](Audit.lean). Its transitive axiom sets are contained in `propext`, `Classical.choice` and `Quot.sound`. Each declaration must appear exactly as often as requested. Missing, conflicting, extra or changed results fail the comparison. A source scan supplements these checks. The [module guide](MODULES.md) and the theorem statements describe the assumptions. An axiom check alone cannot certify that a mathematical statement models a given physical hypothesis.

The [workflow](.github/workflows/check.yml) checks frozen inputs on push or pull request. Its manual run also requests the full Lean job. The project includes no Lean build artifacts or Mathlib checkout.
