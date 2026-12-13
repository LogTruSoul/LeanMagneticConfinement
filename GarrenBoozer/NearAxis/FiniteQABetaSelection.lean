import GarrenBoozer.NearAxis.FiniteQAPressureRay
import GarrenBoozer.NearAxis.PhysicalBetaFamily
import GarrenBoozer.NearAxis.ScalarDiskCoefficientTraces

namespace GarrenBoozer.NearAxis

open Geometry Filter Set MvPolynomial AddCircle
open scoped Topology Nat

noncomputable section

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Quadratic Taylor QA of the actual strength makes the actual
quadratic Taylor jet of the radial Boozer covector toroidally constant
at nonresonant pitch. Higher strength coefficients are unrestricted. -/
theorem betaDiskTaylor_toroidally_constant_of_selected_modes_and_quadratic_qa
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N a : ℝ} {s : Set Transverse}
    (hs : IsOpen s) (h0 : (0 : Transverse) ∈ s) (hB₀ : 0 < B₀) (ha : 0 < a)
    (hSelected : ∀ A : Transverse → C(AddCircle (2*Real.pi),ℂ),
      (∀ᶠ u : Transverse in 𝓝 (0 : Transverse), ∀ t : ℝ,
        A u (t : AddCircle (2*Real.pi)) = (β (transverseSlice t u) : ℂ)) →
      BetaHomogeneousModesRemoved A (ι 0-N))
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2))) (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (B₀*a/2))) (hI₀ : I 0 = 0)
    (hβ : ∀ u ∈ s, ∀ t, ContDiffAt ℝ 2 β (transverseSlice t u))
    (hβPer : ∀ u ∈ s, Function.Periodic (fun t => β (transverseSlice t u)) (2*Real.pi))
    (hb : ∀ u ∈ s, ∀ t, ContDiffAt ℝ 2 b (transverseSlice t u))
    (hbPer : ∀ u ∈ s, Function.Periodic (fun t => b (transverseSlice t u)) (2*Real.pi))
    (hb₀ : b (transverseSlice 0 0) ≠ 0)
    (hQA : ∀ t : ℝ, diskTaylor (b ∘ transverseSlice t) 2 = diskTaylor (b ∘ transverseSlice 0) 2)
    (hTube : ∀ u ∈ s, u ≠ 0 → ∀ t : ℝ,
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t u) B₀ N)
    (t₁ t₂ : ℝ) :
    diskTaylor (β ∘ transverseSlice t₁) 2 = diskTaylor (β ∘ transverseSlice t₂) 2 := by
  let T := 2*Real.pi
  let : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  obtain ⟨A,D,hA,hV,hD⟩ := betaDiskTraces_of_local_C2 (T := T) hs hβ hβPer
  obtain ⟨F,hF,hFV⟩ := pressureStrengthTrace_of_local_C2 (T := T) hs hb hbPer
  have hNear : ∀ᶠ u : Transverse in 𝓝 (0 : Transverse), u ∈ s := hs.mem_nhds h0
  have hA0 := hA.contDiffAt hNear
  have hF0 := hF.contDiffAt hNear
  have hTrace : ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
      A u (t : AddCircle T) = (β (transverseSlice t u) : ℂ) :=
    hNear.mono fun _ hu => hV _ hu
  have hBT : ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
      F u (t : AddCircle T) = b (transverseSlice t u) := hNear.mono fun _ hu => hFV _ hu
  have hbS (t : ℝ) : ContDiffAt ℝ 2 (b ∘ transverseSlice t) 0 :=
    (hb 0 h0 t).comp 0 (transverseInclusion.contDiff.contDiffAt.add contDiffAt_const)
  have hRay (w : Transverse) : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r • w ∈ s := by
    have hc : ContinuousWithinAt (fun r : ℝ => r • w) (Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    exact hc.tendsto.eventually (by simpa only [zero_smul] using hNear)
  have hTheta (w : Transverse) : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      D (r • w) (t : AddCircle T) = (fderiv ℝ β (transverseSlice t (r • w)) basisPhi : ℂ) :=
    (hRay w).mono fun _ hr => hD _ hr
  have hOnRay (w : Transverse) (hn : w ≠ 0) :
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t (r • w)) B₀ N := by
    filter_upwards [hRay w,self_mem_nhdsWithin] with r hr hp t
    exact hTube _ hr (smul_ne_zero (show 0 < r from hp).ne' hn) t
  let ω := ι 0-N
  let shear := iteratedDerivWithin 1 (fun q : ℝ => ι (B₀*q/2)-N) (Icc 0 a) 0
  have hPitch : DiskPeano 2 (fun y => ι (B₀*diskRadiusSquared y/2)-N)
      (C ω+C shear*radiusSquaredPolynomial) := by
    simpa only [boozerPitchTaylor,ω,shear,mul_zero,zero_div] using boozerPitchTaylor_peano B₀ N a hB₀ ha hι
  have hSource := magneticPressureSource_peano hB₀ ha hι hI hG hP hI₀ (hbS 0) hb₀
  have hc := betaTrace_toroidally_constant_of_selected_modes ω (hSelected A hTrace) hA0 ?_
    (t₁ : AddCircle T) (t₂ : AddCircle T)
  · let evalReal (t : ℝ) : C(AddCircle T,ℂ) →L[ℝ] ℝ :=
      Complex.reCLM.comp (ContinuousMap.evalCLM ℝ (t : AddCircle T))
    have hEval (t : ℝ) (k : ℕ) (hk : k ≤ 2) :
        iteratedFDeriv ℝ k (β ∘ transverseSlice t) 0 =
          (evalReal t).compContinuousMultilinearMap (iteratedFDeriv ℝ k A 0) := by
      have he : β ∘ transverseSlice t =ᶠ[𝓝 (0 : Transverse)] evalReal t ∘ A := by
        filter_upwards [hTrace] with u hu
        change β (transverseSlice t u) = (A u (t : AddCircle T)).re
        rw [hu,Complex.ofReal_re]
      rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      exact (evalReal t).iteratedFDeriv_comp_left hA0 (by exact_mod_cast hk)
    have hSame (k : ℕ) (hk : k ≤ 2) :
        iteratedFDeriv ℝ k (β ∘ transverseSlice t₁) 0 =
          iteratedFDeriv ℝ k (β ∘ transverseSlice t₂) 0 := by
      rw [hEval t₁ k hk,hEval t₂ k hk]
      ext v
      change ((iteratedFDeriv ℝ k A 0 v) (t₁ : AddCircle T)).re =
        ((iteratedFDeriv ℝ k A 0 v) (t₂ : AddCircle T)).re
      interval_cases k
      · simpa only [iteratedFDeriv_zero_apply] using congrArg Complex.re hc.1
      · simpa only [iteratedFDeriv_one_apply] using congrArg Complex.re (hc.2.1 (v 0))
      · simpa only [iteratedFDeriv_two_apply] using congrArg Complex.re (hc.2.2 _ _)
    unfold diskTaylor
    apply Finset.sum_congr rfl
    intro k hk
    rw [hSame k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · intro m hm w hn k hk
    have h := boozerPressureRay_allModes_of_quadratic_qa m w hn ω shear hB₀ ha hι hI hG hP
      hA0 hTrace (hTheta w) hPitch hSource (hOnRay w hn) hF0 hbS hBT hb₀ hQA k hk
    have hd : (2*Real.pi*Complex.I*m/(↑T : ℂ)) = (m : ℂ)*Complex.I := by
      apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (by dsimp [T]; positivity : T ≠ 0))).2
      dsimp [T]
      push_cast
      ring
    have hInt (g : C(AddCircle T,ℂ)) : MeasureTheory.Integrable (g : AddCircle T → ℂ) haarAddCircle :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hConst (z : ℂ) : fourierCoeff (⇑(ContinuousMap.const (AddCircle T) z)) m = 0 := by
      change fourierCoeff (fun _ : AddCircle T => z) m = 0
      rw [fourierCoeff_const]
      simp [hm]
    rw [hd,ContinuousMap.coe_add,congrFun (fourierCoeff.add (hInt _) (hInt _)) m] at h
    simpa only [Pi.add_apply,hConst,add_zero] using h

theorem betaDiskTaylor_toroidally_constant_of_quadratic_qa
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N a : ℝ} {s : Set Transverse}
    (hs : IsOpen s) (h0 : (0 : Transverse) ∈ s) (hB₀ : 0 < B₀) (ha : 0 < a)
    (hw : ∀ j : ℤ, (j : ℝ) ≠ ι 0-N) (h₂w : ∀ j : ℤ, (j : ℝ) ≠ 2*(ι 0-N))
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2))) (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (B₀*a/2))) (hI₀ : I 0 = 0)
    (hβ : ∀ u ∈ s, ∀ t, ContDiffAt ℝ 2 β (transverseSlice t u))
    (hβPer : ∀ u ∈ s, Function.Periodic (fun t => β (transverseSlice t u)) (2*Real.pi))
    (hb : ∀ u ∈ s, ∀ t, ContDiffAt ℝ 2 b (transverseSlice t u))
    (hbPer : ∀ u ∈ s, Function.Periodic (fun t => b (transverseSlice t u)) (2*Real.pi))
    (hb₀ : b (transverseSlice 0 0) ≠ 0)
    (hQA : ∀ t : ℝ, diskTaylor (b ∘ transverseSlice t) 2 = diskTaylor (b ∘ transverseSlice 0) 2)
    (hTube : ∀ u ∈ s, u ≠ 0 → ∀ t : ℝ,
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t u) B₀ N)
    (t₁ t₂ : ℝ) :
    diskTaylor (β ∘ transverseSlice t₁) 2 = diskTaylor (β ∘ transverseSlice t₂) 2 :=
  betaDiskTaylor_toroidally_constant_of_selected_modes_and_quadratic_qa hs h0 hB₀ ha
    (fun A _ => betaHomogeneousModesRemoved_of_nonresonance A _ hw h₂w)
    hι hI hG hP hI₀ hβ hβPer hb hbPer hb₀ hQA hTube t₁ t₂

/-- Near the outward-pressure reference, the spectral gap at `1/3`
selects a constant actual β jet for every sufficiently nearby member of
the family with quadratic strength QA. -/
theorem betaDiskTaylor_toroidally_constant_near_pressure_family_of_quadratic_qa
    {B chart : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ : ℝ → ℝ} {s : Set Transverse}
    {N a δ₀ : ℝ} (hs : IsOpen s) (h0 : (0 : Transverse) ∈ s) (ha : 0 < a)
    (hAxisPitch : ContinuousAt (fun δ => ι δ 0-N) δ₀) (hRefPitch : ι δ₀ 0-N = 1/3)
    (hProfiles : ∀ᶠ δ in 𝓝 δ₀, 0 < B₀ δ ∧
      ContDiffOn ℝ 1 (ι δ) (Icc 0 (B₀ δ*a/2)) ∧
      ContDiffOn ℝ 2 (I δ) (Icc 0 (B₀ δ*a/2)) ∧
      ContDiffOn ℝ 2 (G δ) (Icc 0 (B₀ δ*a/2)) ∧
      ContDiffOn ℝ 2 (P δ) (Icc 0 (B₀ δ*a/2)) ∧ I δ 0 = 0)
    (hBeta : ∀ᶠ δ in 𝓝 δ₀,
      (∀ u ∈ s, ∀ t, ContDiffAt ℝ 2 (β δ) (transverseSlice t u)) ∧
      ∀ u ∈ s, Function.Periodic (fun t => β δ (transverseSlice t u)) (2*Real.pi))
    (hStrength : ∀ᶠ δ in 𝓝 δ₀,
      (∀ u ∈ s, ∀ t, ContDiffAt ℝ 2 (b δ) (transverseSlice t u)) ∧
      (∀ u ∈ s, Function.Periodic (fun t => b δ (transverseSlice t u)) (2*Real.pi)) ∧
      b δ (transverseSlice 0 0) ≠ 0 ∧
      ∀ t : ℝ, diskTaylor (b δ ∘ transverseSlice t) 2 = diskTaylor (b δ ∘ transverseSlice 0) 2)
    (hTube : ∀ᶠ δ in 𝓝 δ₀, ∀ u ∈ s, u ≠ 0 → ∀ t : ℝ,
      ∃ χ ρ, BoozerEquilibriumAt (B δ) (chart δ) (p δ) (b δ) (β δ) χ ρ
        (ι δ) (I δ) (G δ) (P δ) (transverseSlice t u) (B₀ δ) N) :
    ∀ᶠ δ in 𝓝 δ₀, ∀ t : ℝ,
      diskTaylor (β δ ∘ transverseSlice t) 2 = diskTaylor (β δ ∘ transverseSlice 0) 2 := by
  have hNonres := beta_nonresonant_near_circular_pressure hAxisPitch hRefPitch
  filter_upwards [hProfiles,hBeta,hStrength,hTube,hNonres] with δ hPr hβ hb hEq hNR t
  obtain ⟨hB₀,hι,hI,hG,hP,hI₀⟩ := hPr
  obtain ⟨hβ,hβPer⟩ := hβ
  obtain ⟨hb,hbPer,hb₀,hQA⟩ := hb
  exact betaDiskTaylor_toroidally_constant_of_quadratic_qa hs h0 hB₀ ha hNR.1 hNR.2
    hι hI hG hP hI₀ hβ hβPer hb hbPer hb₀ hQA hEq t 0

/-- The compact parameter trace of any coefficient of a constant
quadratic β jet equals its reference-section coefficient as a constant
function on the toroidal circle. -/
theorem constant_beta_coefficient_trace_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {δ₀ : ℝ} {β : ℝ → Vec3 ℝ → ℝ}
    (hs : IsOpen s) (hδ₀ : δ₀ ∈ s) (hβ : CompactSpatialDerivativeTraces K s 2 β)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => β δ (T • basisPhi + z)) =ᶠ[𝓝 (transverseSlice t 0)] β δ)
    (hSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ 2 (β δ) (transverseSlice t 0))
    (hConstant : ∀ᶠ δ in 𝓝 δ₀, ∀ t : ℝ,
      diskTaylor (β δ ∘ transverseSlice t) 2 = diskTaylor (β δ ∘ transverseSlice 0) 2)
    (k : Fin 2 →₀ ℕ) :
    ∃ A : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 A s ∧
      (∀ δ ∈ s, ∀ t : ℝ, A δ (t : AddCircle T) = (diskTaylor (β δ ∘ transverseSlice t) 2).coeff k) ∧
      ∀ᶠ δ in 𝓝 δ₀, A δ = ContinuousMap.const (AddCircle T) ((diskTaylor (β δ ∘ transverseSlice 0) 2).coeff k) := by
  obtain ⟨A,hA,hAE⟩ := scalarDiskCoefficientTraces_of_compactFamily hβ 2 le_rfl hK hPer hSlice k
  refine ⟨A,hA,hAE,?_⟩
  filter_upwards [hs.mem_nhds hδ₀,hConstant] with δ hδ hConst
  apply ContinuousMap.ext
  intro θ
  obtain ⟨t,rfl⟩ := Quotient.exists_rep θ
  rw [hAE δ hδ t,hConst t,ContinuousMap.const_apply]

end
end GarrenBoozer.NearAxis
