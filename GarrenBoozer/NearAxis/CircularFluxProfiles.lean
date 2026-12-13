import GarrenBoozer.NearAxis.NormalizedPhysicalPressure
import GarrenBoozer.NearAxis.PressureBetaNormalization

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Filter Set
open scoped Topology

/-- Both circular flux-profile identities follow from the weak
magnetic pressure row. The actual toroidal mean of the radial
covector suffices, with no phase restriction on the quadratic strength. -/
theorem circularFluxProfiles_of_mhd {T : ℝ} [Fact (0 < T)]
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {strength : Transverse → ℝ} {A D : Transverse → C(AddCircle T,ℂ)}
    {r : ℝ} (hr : 0 < r) (a c s B₂₀ : ℝ)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (r/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (r/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (r/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (r/2)))
    (hI₀ : I 0 = 0) (hG₀ : G 0 = 1) (hb₀ : strength 0 = 1)
    (hb : ContDiffAt ℝ 2 strength 0)
    (hbProfile : diskTaylor strength 2 =
      1+C a*uPoly+(C (B₂₀+c)*uPoly^2+C (2*s)*uPoly*vPoly+C (B₂₀-c)*vPoly^2))
    (hA : ContDiffAt ℝ 2 A 0)
    (hTrace : ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
      A u (t : AddCircle T) = (β (transverseSlice t u) : ℂ))
    (hTheta : ∀ u : Transverse, u ≠ 0 → ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      D (e • u) (t : AddCircle T) = (fderiv ℝ β (transverseSlice t (e • u)) basisPhi : ℂ))
    (hTube : ∀ u : Transverse, u ≠ 0 → ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      b (transverseSlice t (e • u)) = strength (e • u) ∧
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t (e • u)) 1 0) :
    let f₂ (f : ℝ → ℝ) := iteratedDerivWithin 1 (fun q : ℝ => f (q/2)) (Icc 0 r) 0
    let f₄ (f : ℝ → ℝ) := iteratedDerivWithin 2 (fun q : ℝ => f (q/2)) (Icc 0 r) 0/2
    f₂ G = -(ι 0)*f₂ I-f₂ P ∧
      f₄ G = -f₂ I*f₂ ι/2-3*a^2*f₂ P/4+B₂₀*f₂ P-(ι 0)*f₄ I-f₄ P+(f₂ P)^2/2 := by
  intro f₂ f₄
  let βMean := fun u => (fourierCoefficientCLM 0 (A u)).re
  have hM : JetEq 2 (normalizedPressureResidual a c s (f₂ P) (f₄ P) (ι 0)
      (f₂ I) (f₄ I) (f₂ ι) (f₂ G) (f₄ G) B₂₀ (diskTaylor βMean 2)) 0 := by
    simpa only [f₂,f₄,βMean,one_mul] using
      normalizedPressureMean_of_mhd hr a c s B₂₀ hι hI hG hP hI₀ hG₀ hb₀ hb hbProfile hA hTrace hTheta hTube
  obtain ⟨h₂,h₄⟩ := normalizedPressure_mean_of_quadratic_jet a c s (f₂ P) (f₄ P) (ι 0)
    (f₂ I) (f₄ I) (f₂ ι) (f₂ G) (f₄ G) B₂₀ (diskTaylor βMean 2) (diskTaylor_totalDegree _ _) hM
  have hFlux : f₂ G+(ι 0)*f₂ I = -f₂ P := by linarith
  rw [hFlux] at h₄
  exact ⟨by linarith only [h₂],by nlinarith only [h₄]⟩

end GarrenBoozer.NearAxis
