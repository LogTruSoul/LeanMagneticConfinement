import GarrenBoozer.Geometry.DiskForceBalance
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Differentials of the radial and angular coordinates, derived in a local
real lift so no global single-valued poloidal angle is required. -/

namespace GarrenBoozer.Geometry

open Filter
open scoped Topology

noncomputable def diskPsi (B₀ : ℝ) (a : Vec3 ℝ) : ℝ := B₀ * (a 0 ^ 2 + a 1 ^ 2) / 2

private theorem hasFDerivAt_axisProj (i : Fin 3) (a : Vec3 ℝ) :
    HasFDerivAt (fun p : Vec3 ℝ ↦ p i) (ContinuousLinearMap.proj (R := ℝ) i) a :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt

theorem fderiv_diskPsi (B₀ : ℝ) (a x : Vec3 ℝ) :
    fderiv ℝ (diskPsi B₀) a x = B₀ * (a 0 * x 0 + a 1 * x 1) := by
  have hu := hasFDerivAt_axisProj 0 a
  have hv := hasFDerivAt_axisProj 1 a
  have h := (((hu.pow 2).add (hv.pow 2)).const_mul (B₀ / 2)).fderiv
  have hEq : diskPsi B₀ = fun p : Vec3 ℝ ↦ (B₀ / 2) * (p 0 ^ 2 + p 1 ^ 2) := by
    ext p
    unfold diskPsi
    ring
  rw [hEq]
  erw [h]
  simp
  ring

theorem fderiv_diskPhi (a x : Vec3 ℝ) :
    fderiv ℝ (fun p : Vec3 ℝ ↦ p 2) a x = x 2 := by
  rw [(hasFDerivAt_axisProj 2 a).fderiv]
  rfl

theorem fderiv_diskChi_of_polar {χ r : Vec3 ℝ → ℝ} (a x : Vec3 ℝ)
    (hχ : DifferentiableAt ℝ χ a) (hq : a 0 ^ 2 + a 1 ^ 2 ≠ 0)
    (hpolar : ∀ᶠ p in 𝓝 a, p 0 = r p * Real.cos (χ p) ∧ p 1 = r p * Real.sin (χ p)) :
    fderiv ℝ χ a x = (-a 1 * x 0 + a 0 * x 1) / (a 0 ^ 2 + a 1 ^ 2) := by
  have heq : (fun p : Vec3 ℝ ↦ p 0 * Real.sin (χ p) - p 1 * Real.cos (χ p)) =ᶠ[𝓝 a]
      (fun _ ↦ 0) := hpolar.mono (by
    intro p hp
    change p 0 * Real.sin (χ p) - p 1 * Real.cos (χ p) = 0
    rw [hp.1, hp.2]
    ring)
  have hu := hasFDerivAt_axisProj 0 a
  have hv := hasFDerivAt_axisProj 1 a
  have hd := ((hu.mul hχ.hasFDerivAt.sin).sub (hv.mul hχ.hasFDerivAt.cos)).fderiv
  have hd0 : fderiv ℝ (fun p : Vec3 ℝ ↦ p 0 * Real.sin (χ p) - p 1 * Real.cos (χ p)) a x = 0 := by
    rw [heq.fderiv_eq]
    simp
  erw [hd] at hd0
  simp at hd0
  have hp := hpolar.self_of_nhds
  have hprod : fderiv ℝ χ a x * (a 0 ^ 2 + a 1 ^ 2) - (-a 1 * x 0 + a 0 * x 1) = 0 := by
    calc
      _ = r a * (a 0 * (Real.cos (χ a) * fderiv ℝ χ a x) + Real.sin (χ a) * x 0 -
          (-(a 1 * (Real.sin (χ a) * fderiv ℝ χ a x)) + Real.cos (χ a) * x 1)) := by
        rw [hp.1, hp.2]
        ring
      _ = 0 := by rw [hd0, mul_zero]
  exact (eq_div_iff hq).mpr (sub_eq_zero.mp hprod)

noncomputable def localBoozerTheta (N : ℝ) (χ : Vec3 ℝ → ℝ) (x : Vec3 ℝ) : ℝ :=
  χ x + N * x 2

private theorem contDiff_axisProj (i : Fin 3) : ContDiff ℝ 2 (fun p : Vec3 ℝ ↦ p i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

theorem contDiff_diskPsi (B₀ : ℝ) : ContDiff ℝ 2 (diskPsi B₀) := by
  unfold diskPsi
  exact (contDiff_const.mul (((contDiff_axisProj 0).pow 2).add ((contDiff_axisProj 1).pow 2))).div_const 2

theorem contDiffAt_localBoozerTheta {χ : Vec3 ℝ → ℝ} {a : Vec3 ℝ}
    (hχ : ContDiffAt ℝ 2 χ a) (N : ℝ) : ContDiffAt ℝ 2 (localBoozerTheta N χ) a :=
  hχ.add (contDiffAt_const.mul (contDiff_axisProj 2).contDiffAt)

theorem fderiv_localBoozerTheta {χ r : Vec3 ℝ → ℝ} (a x : Vec3 ℝ) (N : ℝ)
    (hχ : DifferentiableAt ℝ χ a) (hq : a 0 ^ 2 + a 1 ^ 2 ≠ 0)
    (hpolar : ∀ᶠ p in 𝓝 a, p 0 = r p * Real.cos (χ p) ∧ p 1 = r p * Real.sin (χ p)) :
    fderiv ℝ (localBoozerTheta N χ) a x =
      (-a 1 * x 0 + a 0 * x 1) / (a 0 ^ 2 + a 1 ^ 2) + N * x 2 := by
  have hφ := (hasFDerivAt_axisProj 2 a).const_mul N
  unfold localBoozerTheta
  rw [fderiv_fun_add hχ hφ.differentiableAt, hφ.fderiv]
  simp [fderiv_diskChi_of_polar a x hχ hq hpolar]

end GarrenBoozer.Geometry
