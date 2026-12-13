import GarrenBoozer.NearAxis.QuadraticDiskExpansion
import GarrenBoozer.NearAxis.NormalizedBetaSelection

namespace GarrenBoozer.NearAxis

open MvPolynomial

/-- The two true toroidal mean force equations for an arbitrary
degree-two radial covector polynomial. -/
theorem normalizedPressure_mean_of_quadratic_jet
    (a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ : ℝ) (β : DiskPolynomial ℝ)
    (hDeg : β.totalDegree ≤ 2)
    (hM : JetEq 2 (normalizedPressureResidual a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ β) 0) :
    G₂+w*I₂+p = 0 ∧ 4*G₄+4*w*I₄+2*I₂*ι₂+4*p₄ +
      2*p*(G₂+w*I₂+3*a^2/2-2*B₂₀) = 0 := by
  have hexp := quadraticDisk_expansion β hDeg
  rw [hexp] at hM
  exact normalizedPressure_mean_necessary a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀
    _ _ _ _ _ _ hM

/-- The selected zero-flux-mean radial jet is exactly the
particular quadratic solution of the normalized pressure row. -/
theorem pressureBetaParticular_of_zero_flux_mean_jet
    (a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ : ℝ) (β : DiskPolynomial ℝ)
    (hDeg : β.totalDegree ≤ 2) (hw : w ≠ 0)
    (hMean₀ : transverseCoefficient β 0 0 = 0)
    (hMean₂ : transverseCoefficient β 2 0+transverseCoefficient β 0 2 = 0)
    (hM : JetEq 2 (normalizedPressureResidual a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ β) 0) :
    β = pressureBetaParticular a c s p w 0 0 := by
  have hexp := quadraticDisk_expansion β hDeg
  rw [hexp] at hM
  have hSol := pressureBetaParticular_unique_of_normalizedPressureResidual a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀
    _ _ _ _ _ _ hw hM
  rw [hMean₀,hMean₂,zero_div] at hSol
  rw [hexp, hMean₀]
  exact hSol

end GarrenBoozer.NearAxis
