import GarrenBoozer.Geometry.MHD
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiation of a disk chart resolved into a Frenet frame, in the
normal–binormal–tangent order used by the manuscript. -/

namespace GarrenBoozer.Geometry

open Matrix

/-- The position represented by the three Frenet offset components. -/
noncomputable def frenetPosition (axis normal binormal tangent : Vec3 ℝ) (X Y Z : ℝ) : Vec3 ℝ :=
  axis + X • normal + Y • binormal + Z • tangent

theorem hasDerivAt_frenetPosition_transverse
    (axis normal binormal tangent : Vec3 ℝ) {X Y Z : ℝ → ℝ} {s X' Y' Z' : ℝ}
    (hX : HasDerivAt X X' s) (hY : HasDerivAt Y Y' s) (hZ : HasDerivAt Z Z' s) :
    HasDerivAt (fun u ↦ frenetPosition axis normal binormal tangent (X u) (Y u) (Z u))
      (X' • normal + Y' • binormal + Z' • tangent) s := by
  unfold frenetPosition
  have h := HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (hasDerivAt_const s axis)
    (hX.smul_const normal)) (hY.smul_const binormal)) (hZ.smul_const tangent)
  exact h.congr_deriv (by simp)

/-- The toroidal tangent formula in the `frenet-frame` equation. The four
geometric hypotheses are the Frenet–Serret equations with speed `L`. -/
theorem hasDerivAt_frenetPosition_toroidal
    {axis normal binormal tangent : ℝ → Vec3 ℝ} {X Y Z : ℝ → ℝ} {s L κ τ X' Y' Z' : ℝ}
    (hAxis : HasDerivAt axis (L • tangent s) s)
    (hNormal : HasDerivAt normal ((L * τ) • binormal s - (L * κ) • tangent s) s)
    (hBinormal : HasDerivAt binormal ((-L * τ) • normal s) s)
    (hTangent : HasDerivAt tangent ((L * κ) • normal s) s)
    (hX : HasDerivAt X X' s) (hY : HasDerivAt Y Y' s) (hZ : HasDerivAt Z Z' s) :
    HasDerivAt (fun φ ↦ frenetPosition (axis φ) (normal φ) (binormal φ) (tangent φ) (X φ) (Y φ) (Z φ))
      ((X' - L * τ * Y s + L * κ * Z s) • normal s +
        (Y' + L * τ * X s) • binormal s + (L + Z' - L * κ * X s) • tangent s) s := by
  unfold frenetPosition
  have h := HasDerivAt.add (HasDerivAt.add (HasDerivAt.add hAxis (hX.smul hNormal))
    (hY.smul hBinormal)) (hZ.smul hTangent)
  apply h.congr_deriv
  ext i
  simp [smul_eq_mul]
  ring

end GarrenBoozer.Geometry
