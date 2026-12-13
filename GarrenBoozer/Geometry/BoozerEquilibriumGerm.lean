import GarrenBoozer.Geometry.BoozerEquilibrium

namespace GarrenBoozer.Geometry

open Filter
open scoped Topology

/-- The vacuum and pressure rows of a punctured Boozer chart depend only
on the spatial germs of the chart and β and on the strength value. -/
theorem BoozerEquilibriumAt.congr_germ {B chart chart' : Vec3 ℝ → Vec3 ℝ}
    {p b b' β β' χ r : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ} {a : Vec3 ℝ} {B₀ N : ℝ}
    (h : BoozerEquilibriumAt B chart p b β χ r ι I G P a B₀ N)
    (hChart : chart' =ᶠ[𝓝 a] chart) (hBeta : β' =ᶠ[𝓝 a] β) (hb : b' a = b a) :
    BoozerEquilibriumAt B chart' p b' β' χ r ι I G P a B₀ N := by
  have hPoint := hChart.eq_of_nhds
  have hDeriv : fderiv ℝ chart' a = fderiv ℝ chart a := hChart.fderiv_eq
  have hCoordinates : evaluateDiskCoordinates a B₀ N ι I G β' b' =
      evaluateDiskCoordinates a B₀ N ι I G β b := by simp [evaluateDiskCoordinates, hb, hBeta.eq_of_nhds]
  have hPressure : p ∘ chart' =ᶠ[𝓝 a] p ∘ chart := hChart.fun_comp p
  have hCovariant : pullbackDual B chart' =ᶠ[𝓝 a] pullbackDual B chart := by
    filter_upwards [hChart.eventuallyEq_nhds] with z hz
    have hz' : fderiv ℝ chart' z = fderiv ℝ chart z := hz.fderiv_eq
    funext x
    simp only [pullbackDual, hz.eq_of_nhds, hz']
  have hForm : boozerOneForm (diskPsi B₀) (localBoozerTheta N χ) (fun z ↦ z 2) β I G =ᶠ[𝓝 a]
      boozerOneForm (diskPsi B₀) (localBoozerTheta N χ) (fun z ↦ z 2) β' I G := by
    filter_upwards [hBeta] with z hz
    funext x
    simp only [boozerOneForm,hz]
  exact {
    axisStrength := h.axisStrength
    offAxis := h.offAxis
    equilibrium := hPoint.symm ▸ h.equilibrium
    fieldDifferentiable := hPoint.symm ▸ h.fieldDifferentiable
    pressureDifferentiable := hPoint.symm ▸ h.pressureDifferentiable
    chartSmooth := h.chartSmooth.congr_of_eventuallyEq hChart
    angleSmooth := h.angleSmooth
    betaDifferentiable := h.betaDifferentiable.congr_of_eventuallyEq hBeta
    polarCoordinates := h.polarCoordinates
    currentDifferentiable := h.currentDifferentiable
    toroidalProfileDifferentiable := h.toroidalProfileDifferentiable
    fluxPressureDifferentiable := h.fluxPressureDifferentiable
    pressureProfile := hPressure.trans h.pressureProfile
    covariantForm := hCovariant.trans (h.covariantForm.trans hForm)
    volumeNonzero := by rw [hCoordinates]; exact h.volumeNonzero
    contravariantField := by simpa only [hPoint,hDeriv,hCoordinates] using h.contravariantField
    fluxForm := by simpa only [hPoint,hDeriv,hCoordinates] using h.fluxForm }

end GarrenBoozer.Geometry
