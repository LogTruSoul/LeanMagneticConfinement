import GarrenBoozer.Geometry.DiskPullback
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Commutation of the first transverse and toroidal derivatives at the axis. -/

namespace GarrenBoozer.Geometry

open Filter
open scoped Topology

noncomputable def axisCoordinate : ℝ →L[ℝ] Vec3 ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight basisPhi

/-- If a transverse linear coefficient is zero along the axis, its toroidal
derivative is zero as a transverse coefficient of `∂φ Z`. Only a `C²`
scalar offset `Z` is needed. -/
theorem mixedAxisDerivative_eq_zero {Z : Vec3 ℝ → ℝ} {φ : ℝ} (x : Vec3 ℝ)
    (hZ : ContDiffAt ℝ 2 Z (axisCoordinate φ))
    (hz : ∀ᶠ s in 𝓝 φ, fderiv ℝ Z (axisCoordinate s) x = 0) :
    fderiv ℝ (fun a ↦ fderiv ℝ Z a basisPhi) (axisCoordinate φ) x = 0 := by
  have hZ' : DifferentiableAt ℝ (fderiv ℝ Z) (axisCoordinate φ) :=
    (hZ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hEval (v w : Vec3 ℝ) :
      fderiv ℝ (fun a ↦ fderiv ℝ Z a v) (axisCoordinate φ) w =
        fderiv ℝ (fderiv ℝ Z) (axisCoordinate φ) w v := by
    rw [fderiv_clm_apply hZ' (differentiableAt_const v)]
    simp
  have hf : DifferentiableAt ℝ (fun a ↦ fderiv ℝ Z a x) (axisCoordinate φ) :=
    hZ'.clm_apply (differentiableAt_const x)
  have hpath : HasDerivAt axisCoordinate basisPhi φ := by
    simpa [axisCoordinate] using axisCoordinate.hasFDerivAt.hasDerivAt (x := φ)
  have hComp := (hf.hasFDerivAt.comp_hasDerivAt φ hpath).deriv
  have hh : (fun s ↦ fderiv ℝ Z (axisCoordinate s) x) =ᶠ[𝓝 φ] (fun _ ↦ 0) := hz
  have hComp₀ : deriv (fun s ↦ fderiv ℝ Z (axisCoordinate s) x) φ = 0 := by
    rw [hh.deriv_eq, deriv_const]
  have hComp₁ : fderiv ℝ (fun a ↦ fderiv ℝ Z a x) (axisCoordinate φ) basisPhi = 0 :=
    hComp.symm.trans hComp₀
  rw [hEval x basisPhi] at hComp₁
  rw [hEval basisPhi x, (hZ.isSymmSndFDerivAt (by simp)).eq x basisPhi]
  exact hComp₁

end GarrenBoozer.Geometry
