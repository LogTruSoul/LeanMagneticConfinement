# LeanMagneticConfinement

Lean 4 tools for working with magnetohydrostatic equilibria near a magnetic axis. The library starts with spatial fields and Boozer disk coordinates. It connects finite regularity to Taylor coefficients, Fourier modes and algebraic compatibility conditions.

[Module guide](MODULES.md) · [Examples](Examples.lean) · [Verification](VERIFICATION.md) · [中文概览](OVERVIEW_CN.md) · [Authors and terms](AUTHORS.md)

## Use the library

Install Git, Elan and Python 3.10 or later. Clone and verify the release with the following commands.

```sh
git clone --branch v0.1.0+arxiv.2 --single-branch https://github.com/LogTruSoul/LeanMagneticConfinement.git
cd LeanMagneticConfinement
python3 -B scripts/verify.py --fetch-cache
```

This builds the library, checks the examples and audits the exported results. The cache option prefetches the required Mathlib artifacts. Omit it when the pinned dependencies are already available locally. On Windows use `python` and a short checkout path. For incremental verification add `--allow-existing-build`.

The package uses Lean 4.36.0 and [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). For a downstream Lake project with a sibling checkout, add the following to its `lakefile.toml` and use the same `lean-toolchain`.

```toml
[[require]]
name = "magnetic_confinement"
path = "../LeanMagneticConfinement"
```

Import the entire library with `import MagneticConfinement` or select a specific interface.

```lean
import MagneticConfinement.Magnetohydrostatics

#check GarrenBoozer.Geometry.MagnetohydrostaticAt
#check GarrenBoozer.Geometry.forceBalance_exterior
#check GarrenBoozer.Geometry.rawResiduals_of_mhd_offAxis
```

## Interfaces

| Import after `MagneticConfinement.` | What it provides |
| --- | --- |
| [Magnetohydrostatics](MagneticConfinement/Magnetohydrostatics.lean) | Force balance, flux and metric identities on a regular Boozer disk |
| [MagneticGeometry](MagneticConfinement/MagneticGeometry.lean) | Frenet frames, variations of a circular axis, rigid motions and gauge |
| [FiniteJets](MagneticConfinement/FiniteJets.lean) | Finite Taylor and Peano calculus, parameter traces and products |
| [NearAxis](MagneticConfinement/NearAxis.lean) | Residual equations, pressure modes, Riccati and finite-order closure |
| [FourierPerturbations](MagneticConfinement/FourierPerturbations.lean) | Weak periodic derivatives, finite spectra and convolution |
| [ExactAlgebra](MagneticConfinement/ExactAlgebra.lean) | Polynomial quotients, good reduction and constrained minima |
| [Vacuum](MagneticConfinement/Vacuum.lean) | Cylindrical harmonic potentials and local analytic constructions |

Existing declarations retain the `GarrenBoozer` namespace. Mathlib is the only direct external Lake dependency. The specialized pressure polynomials, finite-field witness data and final paper proofs live in [GarrenBoozerRigidity](https://github.com/LogTruSoul/GarrenBoozerRigidity). The paper repository includes the matching library revision for independent reproduction.

## Credit

Hanxiao Zhang independently verified the results, revised the manuscript and completed the Lean 4 formalization. Hanxiao Zhang and Tailin Wu are the corresponding authors. See [citation metadata](CITATION.cff) and [contribution guidance](CONTRIBUTING.md).

## Citation

Xinan Dai, Hanxiao Zhang and Tailin Wu (2026). [*Local Nonlinear Rigidity of Quasi-Axisymmetric Magnetohydrostatic Equilibria Near a Circular Axis*](https://arxiv.org/abs/2612.03976), arXiv:2612.03976. The proofs correspond to the revision submitted as v2.

For a reproduction, also cite Hanxiao Zhang, [*LeanMagneticConfinement*](https://github.com/LogTruSoul/LeanMagneticConfinement), `v0.1.0+arxiv.2`, and the Git commit used. The tag identifies this distribution. The Lake package version remains `0.1.0`.

## License

The original Lean sources and software are available under [Apache-2.0](LICENSE). See [attribution and scope](AUTHORS.md) for third-party material.
