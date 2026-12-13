import GarrenBoozer.NearAxis.FluxDerivativeScaling
import GarrenBoozer.NearAxis.NormalizedPressureJet
import GarrenBoozer.NearAxis.PhysicalPressureMean

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Filter Set AddCircle
open scoped Topology

private theorem pressure_add_source (pitch current covariant pressure : DiskPolynomial ℝ) :
    pitch + (-covariant-current-pressure) = pitch-(covariant+current)-pressure := by abel

/-- The normalized quadratic pressure residual of the mean of the
actual radial covector follows from the exact MHD force law. The
profiles in this statement are actual one-sided derivatives at the axis. -/
theorem normalizedPressureMean_of_mhd {T : ℝ} [Fact (0 < T)]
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
    (hTrace : ∀ᶠ y : Transverse in 𝓝 (0 : Transverse), ∀ t : ℝ,
      A y (t : AddCircle T) = (β (transverseSlice t y) : ℂ))
    (hTheta : ∀ w : Transverse, w ≠ 0 → ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      D (e • w) (t : AddCircle T) = (fderiv ℝ β (transverseSlice t (e • w)) basisPhi : ℂ))
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      b (transverseSlice t (e • w)) = strength (e • w) ∧
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t (e • w)) 1 0) :
    let p₂ (f : ℝ → ℝ) := iteratedDerivWithin 1 (fun q : ℝ => f (1*q/2)) (Icc 0 r) 0
    let p₄ (f : ℝ → ℝ) := iteratedDerivWithin 2 (fun q : ℝ => f (1*q/2)) (Icc 0 r) 0 / 2
    let βMean := fun w => (fourierCoefficientCLM 0 (A w)).re
    JetEq 2 (normalizedPressureResidual a c s (p₂ P) (p₄ P) (ι 0)
      (p₂ I) (p₄ I) (p₂ ι) (p₂ G) (p₄ G) B₂₀ (diskTaylor βMean 2)) 0 := by
  intro p₂ p₄ βMean
  let ιq : ℝ → ℝ := fun q => ι ((1 : ℝ)*q/2)
  have hιq : ContDiffOn ℝ 1 ιq (Icc 0 r) :=
    contDiffOn_scaledFlux (by norm_num : (0 : ℝ) < 1)
      (by simpa only [one_mul] using hι)
  have hPitch : DiskPeano 2 (fun y => ι (1*diskRadiusSquared y/2)-0)
      (C (ι 0)+C (p₂ ι)*radiusSquaredPolynomial) := by
    have hi := diskPeano_firstOrderFluxProfile hr hιq
    simpa only [ιq, p₂, mul_zero, zero_div, sub_zero] using hi
  have hDeriv (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 (r/2))) :
      fluxDerivativeDiskJet f 1 r =
        C (2*p₂ f)+C (4*p₄ f)*radiusSquaredPolynomial := by
    have h := fluxDerivativeDiskJet_eq_scaledCoefficients (by norm_num : (0 : ℝ) < 1) hr
      (by simpa only [one_mul] using hf)
    simpa only [p₂,p₄,div_one] using h
  have hSource := magneticPressureSource_peano (by norm_num : (0 : ℝ) < 1) hr
    (by simpa only [one_mul] using hι) (by simpa only [one_mul] using hI)
    (by simpa only [one_mul] using hG) (by simpa only [one_mul] using hP)
    hI₀ hb (hb₀.symm ▸ (one_ne_zero : (1 : ℝ) ≠ 0))
  have hMean := boozerPressureMeanJet_of_mhd (ι 0) (p₂ ι) hA hTrace hTheta hPitch hSource hTube
  have hNormalized := normalizedPressureResidual_matches_physical_jet a c s (p₂ P) (p₄ P)
    (ι 0) (p₂ I) (p₄ I) (p₂ ι) (p₂ G) (p₄ G) B₂₀ (diskTaylor βMean 2)
  rw [hDeriv I hI, hDeriv G hG, hDeriv P hP, hbProfile] at hMean
  simp only [mul_zero, zero_div, hG₀, map_one, ← map_add, ← pow_two, zero_sub] at hMean
  have hRadius : radiusSquaredPolynomial = (uPoly^2+vPoly^2 : DiskPolynomial ℝ) := rfl
  rw [hRadius,pressure_add_source] at hMean
  intro i hi
  exact (hNormalized i hi).symm.trans (hMean i hi)

end GarrenBoozer.NearAxis
