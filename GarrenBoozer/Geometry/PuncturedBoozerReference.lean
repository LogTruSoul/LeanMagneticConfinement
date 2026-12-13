import GarrenBoozer.Geometry.BoozerEquilibrium
import GarrenBoozer.NearAxis.DiskDerivativeTaylor

namespace GarrenBoozer.Geometry

open NearAxis Matrix Set Filter
open scoped Topology

/-- In zero helicity the angular component of the physical dual
of the field is the toroidal covariant flux profile. -/
theorem BoozerEquilibriumAt.toroidalCov_zeroHelicity
    {B X : Vec3 ℝ → Vec3 ℝ} {p b β χ r : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {a : Vec3 ℝ} {B₀ : ℝ} (h : BoozerEquilibriumAt B X p b β χ r ι I G P a B₀ 0) :
    B (X a) ⬝ᵥ fderiv ℝ X a basisPhi = G (diskPsi B₀ a) := by
  simpa [pullbackDual,evaluateDiskCoordinates,DiskCoordinates.covector,DiskCoordinates.dtheta,
    DiskCoordinates.dchi,DiskCoordinates.dpsi,basisPhi] using h.diskCovector basisPhi

/-- The regular angular covariant and contravariant Boozer identities
extend to the circular axis from the original punctured tube. -/
theorem zeroHelicityBoozerRows_at_axis_of_punctured
    {B X : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {F : Transverse → ℝ} {B₀ : ℝ} (φ : ℝ)
    (hX : ContDiffAt ℝ 2 X (transverseSlice φ 0))
    (hB : ContinuousAt B (X (transverseSlice φ 0)))
    (hF : ContinuousAt F 0) (hF₀ : F 0 ≠ 0)
    (hι : ContinuousAt (fun u : Transverse => ι (diskPsi B₀ (transverseSlice 0 u))) 0)
    (hI : ContinuousAt (fun u : Transverse => I (diskPsi B₀ (transverseSlice 0 u))) 0)
    (hG : ContinuousAt (fun u : Transverse => G (diskPsi B₀ (transverseSlice 0 u))) 0)
    (hTube : ∀ᶠ u : Transverse in 𝓝[≠] (0 : Transverse),
      b (transverseSlice φ u) = F u ∧ ∃ χ r,
        BoozerEquilibriumAt B X p b β χ r ι I G P (transverseSlice φ u) B₀ 0) :
    let a := transverseSlice φ 0
    B (X a) ⬝ᵥ fderiv ℝ X a basisPhi = G 0 ∧
      fderiv ℝ X a basisPhi = ((G 0+ι 0*I 0)/(F 0)^2) • B (X a) := by
  intro a
  let ψ (u : Transverse) := diskPsi B₀ (transverseSlice 0 u)
  let slice := transverseSlice φ
  let b' := B ∘ X ∘ slice
  let DX := fderiv ℝ X ∘ slice
  let direction (u : Transverse) : Vec3 ℝ := ![-(ι (ψ u))*u 1,ι (ψ u)*u 0,1]
  let T (u : Transverse) := (G (ψ u)+ι (ψ u)*I (ψ u))/(F u)^2
  have hψ (u : Transverse) : diskPsi B₀ (slice u) = ψ u := by
    simp [slice,ψ,diskPsi,transverseSlice_coordinates]
  have hψ₀ : ψ 0 = 0 := by simp [ψ,diskPsi,transverseSlice_coordinates]
  have hSlice : ContinuousAt slice 0 :=
    transverseInclusion.continuous.continuousAt.add continuousAt_const
  have hCompose : ContinuousAt (X ∘ slice) 0 := hX.continuousAt.comp hSlice
  have hb' : ContinuousAt b' 0 := ContinuousAt.comp (f := X ∘ slice) hB hCompose
  have hDX : ContinuousAt DX 0 := (hX.continuousAt_fderiv (by norm_num)).comp hSlice
  have hΦ := hDX.clm_apply (continuousAt_const (y := (basisPhi : Vec3 ℝ)))
  have hCovC : ContinuousAt (fun u => b' u ⬝ᵥ DX u basisPhi) 0 := by
    have hf := continuousAt_pi.mp hb'
    have hg := continuousAt_pi.mp hΦ
    have hc := (((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 2))
    change ContinuousAt (fun u => b' u 0 * DX u basisPhi 0 + b' u 1 * DX u basisPhi 1 +
      b' u 2 * DX u basisPhi 2) 0 at hc
    simpa only [dotProduct,Fin.sum_univ_three] using hc
  have hDir : ContinuousAt direction 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact hι.neg.mul (continuous_apply 1).continuousAt
    · exact hι.mul (continuous_apply 0).continuousAt
    · exact continuousAt_const
  have hDir₀ : direction 0 = basisPhi := by
    ext i
    fin_cases i <;> simp [direction,basisPhi]
  have hT : ContinuousAt T 0 := (hG.add (hι.mul hI)).div (hF.pow 2) (pow_ne_zero _ hF₀)
  have hT₀ : T 0 = (G 0+ι 0*I 0)/(F 0)^2 := by simp only [T,hψ₀]
  have hCov : (fun u => b' u ⬝ᵥ DX u basisPhi) =ᶠ[𝓝[≠] (0 : Transverse)] fun u => G (ψ u) := by
    filter_upwards [hTube] with u hu
    obtain ⟨_,_,h⟩ := hu.2
    have he := h.toroidalCov_zeroHelicity
    change b' u ⬝ᵥ DX u basisPhi = G (diskPsi B₀ (slice u)) at he
    rwa [hψ] at he
  have hContra : (fun u => DX u (direction u)) =ᶠ[𝓝[≠] (0 : Transverse)] fun u => T u • b' u := by
    filter_upwards [hTube] with u hu
    obtain ⟨hb,_,_,h⟩ := hu
    have he := h.contravariantField
    change DX u ![-(ι (diskPsi B₀ (slice u))-0)*(slice u) 1,
       (ι (diskPsi B₀ (slice u))-0)*(slice u) 0,1] =
       ((G (diskPsi B₀ (slice u))+ι (diskPsi B₀ (slice u))*I (diskPsi B₀ (slice u))) /
          (b (slice u))^2) • b' u at he
    rw [hψ,show b (slice u) = F u from hb,sub_zero] at he
    simpa [direction,T,slice,transverseSlice_coordinates] using he
  have h₁ := tendsto_nhds_unique_of_eventuallyEq (hCovC.continuousWithinAt.tendsto)
    (hG.continuousWithinAt.tendsto) hCov
  have h₂ := tendsto_nhds_unique_of_eventuallyEq
    ((hDX.clm_apply hDir).continuousWithinAt.tendsto) ((hT.smul hb').continuousWithinAt.tendsto) hContra
  change B (X a) ⬝ᵥ fderiv ℝ X a basisPhi = G (ψ 0) at h₁
  change fderiv ℝ X a (direction 0) = T 0 • B (X a) at h₂
  rw [hψ₀] at h₁
  rw [hDir₀,hT₀] at h₂
  exact ⟨h₁,h₂⟩

end GarrenBoozer.Geometry
