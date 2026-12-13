import GarrenBoozer.NearAxis.ToroidalTaylor
import GarrenBoozer.NearAxis.AxisChartJets
import GarrenBoozer.NearAxis.ToroidalAxisTraces

namespace GarrenBoozer.NearAxis

open Geometry Matrix Filter
open scoped Topology

/-- Toroidal differentiation commutes with the actual meridional
Taylor coefficients of rotating Frenet offsets. Only one angular
derivative of the frame enters the proof. -/
theorem hasDerivAt_FrenetOffsetTaylor_coeff {chart : Vec3 ℝ → Vec3 ℝ}
    {frame : ℝ → Fin 3 → Vec3 ℝ} {φ : ℝ} (i : Fin 3) (n : ℕ) (hn : n ≤ 3)
    (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hFrame : ∀ t, ∀ j, DifferentiableAt ℝ (fun z => frame z j) t)
    (d : Fin 2 →₀ ℕ) :
    let f := physicalFrameOffsets chart (diskAxisCurve chart) frame
    HasDerivAt (fun t => (diskTaylor (meridionalOffsets f t i) n).coeff d)
      ((diskTaylor (meridionalOffsetsToroidal f φ i) n).coeff d) φ := by
  intro f
  simp only [coeff_diskTaylor_formula]
  apply HasDerivAt.fun_sum
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hk₄ : k+1 ≤ 4 := Nat.succ_le_succ (hkn.trans hn)
  apply HasDerivAt.fun_sum
  intro idx _
  let w : Fin k → Transverse := fun j => Pi.single (idx j) 1
  suffices hd : HasDerivAt (fun t => iteratedFDeriv ℝ k (meridionalOffsets f t i) 0 w)
      (iteratedFDeriv ℝ k (meridionalOffsetsToroidal f φ i) 0 w) φ by
    exact (hd.const_mul ((Nat.factorial k : ℝ)⁻¹)).mul_const _
  by_cases hk₀ : k = 0
  · subst k
    have hBelow (t : ℝ) : (actualDiskJetData f t).VanishesBelow 1 :=
      diskAxisJetData_vanishesBelow frame t ((hChart t).differentiableAt (by norm_num)) (hFrame t)
    have hBase (t : ℝ) : meridionalOffsets f t i 0 = 0 := by
      rw [← diskTaylor_coeff_zero (meridionalOffsets f t i) 4]
      exact (hBelow t i).1 0 (by simp)
    have hTor : meridionalOffsetsToroidal f φ i 0 = 0 := by
      rw [← diskTaylor_coeff_zero (meridionalOffsetsToroidal f φ i) 3]
      exact (hBelow φ i).2 0 (by simp)
    change HasDerivAt (fun t => meridionalOffsets f t i 0) (meridionalOffsetsToroidal f φ i 0) φ
    simpa only [hBase,hTor] using hasDerivAt_const φ (0 : ℝ)
  · have hK (t : ℝ) : ContDiffAt ℝ k chart (transverseSlice t 0) :=
      (hChart t).of_le (by exact_mod_cast (hkn.trans hn).trans (by decide : 3 ≤ 4))
    have hK' : ContDiffAt ℝ (k+1 : ℕ) chart (transverseSlice φ 0) :=
      (hChart φ).of_le (by exact_mod_cast hk₄)
    have hD := hasDerivAt_iteratedFDeriv_transverseSlice
      (show ContDiffAt ℝ ((k : WithTop ℕ∞)+1) chart (transverseSlice φ 0) by exact_mod_cast hK') w
    have hF := (hFrame φ i).hasDerivAt
    have hAxis := (contDiffAt_diskAxisCurve (hChart φ)).differentiableAt (by norm_num)
    have hDot := hasDerivAt_frameDot hF hD
    have hValue (t : ℝ) : iteratedFDeriv ℝ k (meridionalOffsets f t i) 0 w =
        frame t i ⬝ᵥ iteratedFDeriv ℝ k (chart ∘ transverseSlice t) 0 w := by
      rw [physicalFrameOffsets_iteratedFDeriv _ _ _ _ _ hk₀ (hK t),
        iteratedFDeriv_transverseSlice t k (hK t) w]
    have hFunction : (fun t => iteratedFDeriv ℝ k (meridionalOffsets f t i) 0 w) =
        (fun t => frame t i ⬝ᵥ iteratedFDeriv ℝ k (chart ∘ transverseSlice t) 0 w) := funext hValue
    let D : Vec3 ℝ → Vec3 ℝ := fun z => fderiv ℝ chart z basisPhi
    have hDD : ContDiffAt ℝ k D (transverseSlice φ 0) :=
      (hK'.fderiv_right (by push_cast; rfl)).clm_apply contDiffAt_const
    rw [hFunction, physicalFrameOffsets_toroidal_iteratedFDeriv i k hk₀ hK' hAxis.hasDerivAt hF]
    have hTor : iteratedFDeriv ℝ k (D ∘ transverseSlice φ) 0 w =
        iteratedFDeriv ℝ (k+1) chart (transverseSlice φ 0)
          (Fin.snoc (fun j => transverseInclusion (w j)) basisPhi) := by
      rw [iteratedFDeriv_transverseSlice φ k hDD w,
        iteratedFDeriv_directional_at basisPhi k hK']
    rw [← hTor, ← iteratedFDeriv_transverseSlice φ k (hK φ) w]
    exact hDot

end GarrenBoozer.NearAxis
