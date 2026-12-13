# Reproducing and proposing changes

For reproducibility reports, state the tag, Git commit, operating system, `lake env lean --version` and the first failing step. Remove personal paths and credentials before sharing logs.

Keep mathematical assumptions explicit. Give a small example for new public interfaces and preserve the distinction between a physical equilibrium, a finite jet and a numerical experiment. Add every new proof endpoint to `Audit.lean`. Accept only `propext`, `Classical.choice` and `Quot.sound` in the transitive axiom sets.

Use `lake build` for development. The release checks compare against a specific frozen set. For a new version review changes to the source and configuration digests, module ownership, audit declarations and reference output alongside the mathematics. Rebuild from a fresh directory before tagging. Do not run `lake update` when reproducing a release.

The public imports live under `MagneticConfinement`. Keep this library independently usable with Mathlib. Parameter-specific data, paper-specific inequalities and large generated certificates belong in the paper repository.
