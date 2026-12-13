import GarrenBoozer.NearAxis.AxisChartJets
import GarrenBoozer.NearAxis.AxisNormalization

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Matrix

noncomputable section

theorem boozerFluxCombinationTaylor_axisCoeff (ι I G : ℝ → ℝ) (B₀ a : ℝ) :
    (boozerFluxCombinationTaylor ι I G B₀ a).coeff 0 = G 0 := by
  change constantCoeff (boozerFluxCombinationTaylor ι I G B₀ a) = G 0
  have hQ : constantCoeff (radiusSquaredPolynomial : DiskPolynomial ℝ) = 0 := by
    simp [radiusSquaredPolynomial]
  simp [boozerFluxCombinationTaylor, hQ]

theorem boozerMetricTarget_axisCoeff (ι I G : ℝ → ℝ) (β b : Vec3 ℝ → ℝ) (B₀ φ a : ℝ)
    (hb : b (transverseSlice φ 0) ≠ 0) :
    (boozerGeometricTargetsTaylor ι I G β b B₀ φ a 1).coeff 0 =
      (G 0 / b (transverseSlice φ 0))^2 := by
  let p := diskTaylor (b ∘ transverseSlice φ) 3
  have hp : constantCoeff p = b (transverseSlice φ 0) :=
    diskTaylor_coeff_zero (b ∘ transverseSlice φ) 3
  have hp₀ : p.coeff 0 ≠ 0 := by
    change constantCoeff p ≠ 0
    rwa [hp]
  have hinv := (transverseInverse_correct 3 p hp₀)
    (0 : Fin 2 →₀ ℕ) (by simp)
  change constantCoeff (transverseInverse 3 p*p) = constantCoeff (1 : DiskPolynomial ℝ) at hinv
  rw [map_mul, hp, map_one] at hinv
  have hInvCoeff : constantCoeff (transverseInverse 3 p) = (b (transverseSlice φ 0))⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hb).mpr hinv
  let s := boozerFluxCombinationTaylor ι I G B₀ a * transverseInverse 3 p
  change constantCoeff (s*s) = _
  have hs : constantCoeff s = G 0 / b (transverseSlice φ 0) := by
    dsimp only [s]
    rw [map_mul, hInvCoeff, div_eq_mul_inv]
    exact congrArg (fun z : ℝ => z * (b (transverseSlice φ 0))⁻¹)
      (boozerFluxCombinationTaylor_axisCoeff ι I G B₀ a)
  rw [map_mul, hs, pow_two]

/-- The actual Boozer axis speed is fixed by the flux values and the axis
field strength. In particular, under QA the speed's parameter variations
are toroidally constant. -/
theorem diskAxisSpeed_of_metricTargetJet {chart : Vec3 ℝ → Vec3 ℝ}
    (ι I G : ℝ → ℝ) (β b : Vec3 ℝ → ℝ) (B₀ N φ a : ℝ)
    (hChart : ContDiffAt ℝ 4 chart (transverseSlice φ 0))
    (hInv : (fderiv ℝ chart (transverseSlice φ 0)).IsInvertible)
    (hCurv : let v := deriv (curveAxisTangent (diskAxisCurve chart)) φ; 0 < v ⬝ᵥ v)
    (hb : b (transverseSlice φ 0) ≠ 0)
    (hMetric :
      let γ := diskAxisCurve chart
      let frame := fun t => ![curveAxisNormal γ t, curveAxisBinormal γ t, curveAxisTangent γ t]
      let q := actualDiskJetData (physicalFrameOffsets chart γ frame) φ
      JetEq 3 (q.rawMetric (curveAxisSpeed γ φ) (curveAxisCurvature γ φ) (curveAxisTorsion γ φ)
        (boozerPitchTaylor ι B₀ N a) (boozerGeometricTargetsTaylor ι I G β b B₀ φ a 1)) 0) :
    curveAxisSpeed (diskAxisCurve chart) φ = |G 0 / b (transverseSlice φ 0)| := by
  let γ := diskAxisCurve chart
  let f := fun t => ![curveAxisNormal γ t, curveAxisBinormal γ t, curveAxisTangent γ t]
  have hReg := hChart.differentiableAt (by norm_num)
  have hSpeed := diskAxisCurve_positiveSpeed hReg hInv
  have hΓ : ContDiffAt ℝ 3 γ φ := diskAxisCurve_contDiff hChart
  obtain ⟨_,_,_,hT,hN,hB⟩ := curveAxisFrenet_of_contDiff φ hΓ hSpeed hCurv
  have hFrame (i : Fin 3) : DifferentiableAt ℝ (fun t => f t i) φ := by
    fin_cases i
    · exact hN.differentiableAt
    · exact hB.differentiableAt
    · exact hT.differentiableAt
  exact axisSpeed_of_poloidalMetricJet _ _ _ _ (G 0) (b (transverseSlice φ 0)) _ _ 3
    (diskAxisJetData_vanishesBelow f φ hReg hFrame) (Real.sqrt_pos.2 hSpeed)
    (boozerMetricTarget_axisCoeff ι I G β b B₀ φ a hb) hMetric

end

end GarrenBoozer.NearAxis
