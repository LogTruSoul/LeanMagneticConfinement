import GarrenBoozer.NearAxis.PhysicalBeta
import GarrenBoozer.NearAxis.BoozerProfileAssembly

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Set Filter
open scoped Topology

/-- On the outward-pressure family, the actual quadratic radial
covector jet is toroidally constant near the circular reference.
The nearby flux normalization and pitch may vary with the parameter. -/
theorem betaDiskTaylor_toroidally_constant_near_pressure_family
    {B chart : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ : ℝ → ℝ}
    {strength : ℝ → Transverse → ℝ} {s : Set Transverse}
    {N a δ₀ : ℝ} (hs : IsOpen s) (h0 : (0 : Transverse) ∈ s) (ha : 0 < a)
    (hAxisPitch : ContinuousAt (fun δ => ι δ 0-N) δ₀)
    (hRefPitch : ι δ₀ 0-N = 1/3)
    (hProfiles : ∀ᶠ δ : ℝ in 𝓝 δ₀,
      0 < B₀ δ ∧ ContDiffOn ℝ 1 (ι δ) (Icc 0 (B₀ δ*a/2)))
    (hBeta : ∀ᶠ δ : ℝ in 𝓝 δ₀,
      (∀ u ∈ s, ∀ t, ContDiffAt ℝ 2 (β δ) (transverseSlice t u)) ∧
        (∀ u ∈ s, Function.Periodic (fun t => β δ (transverseSlice t u)) (2*Real.pi)))
    (hTube : ∀ᶠ δ : ℝ in 𝓝 δ₀, ∀ u ∈ s, u ≠ 0 → ∀ t : ℝ,
      b δ (transverseSlice t u) = strength δ u ∧
        ∃ χ ρ, BoozerEquilibriumAt (B δ) (chart δ) (p δ) (b δ) (β δ) χ ρ
          (ι δ) (I δ) (G δ) (P δ) (transverseSlice t u) (B₀ δ) N) :
    ∀ᶠ δ : ℝ in 𝓝 δ₀, ∀ t : ℝ,
      diskTaylor (β δ ∘ transverseSlice t) 2 = diskTaylor (β δ ∘ transverseSlice 0) 2 := by
  have hNonresonant := beta_nonresonant_near_circular_pressure hAxisPitch hRefPitch
  filter_upwards [hProfiles,hBeta,hTube,hNonresonant] with δ hP hβ hT hw t
  let w := fun q : ℝ => ι δ (B₀ δ*q/2)-N
  let shear := iteratedDerivWithin 1 w (Icc 0 a) 0
  have hPitch : DiskPeano 2 (fun y => ι δ (B₀ δ*diskRadiusSquared y/2)-N)
      (C (ι δ 0-N) + C shear*radiusSquaredPolynomial) := by
    have h := boozerPitchTaylor_peano (B₀ δ) N a hP.1 ha hP.2
    simpa only [boozerPitchTaylor, w, shear, mul_zero, zero_div] using h
  exact betaDiskTaylor_toroidally_constant_of_mhd (ι δ 0-N) shear hs h0 hw.1 hw.2
    hβ.1 hβ.2 hPitch hT t 0

end GarrenBoozer.NearAxis
