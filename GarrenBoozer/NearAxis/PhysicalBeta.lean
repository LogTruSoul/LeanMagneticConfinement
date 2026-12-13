import GarrenBoozer.NearAxis.BetaDiskTraces
import GarrenBoozer.NearAxis.BetaModeSelection

namespace GarrenBoozer.NearAxis

open Geometry Filter Set
open scoped Topology

noncomputable section

/-- The quadratic Taylor polynomial of the original radial covariant
coefficient is toroidally constant on the nonresonant pressure branch.
The angular Fourier traces are constructed on the common tube. -/
theorem betaDiskTaylor_toroidally_constant_of_mhd
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N : ℝ} {strength : Transverse → ℝ} {s : Set Transverse}
    (ω ω₂ : ℝ) (hs : IsOpen s) (h0 : (0 : Transverse) ∈ s)
    (hw : ∀ j : ℤ, (j : ℝ) ≠ ω) (h₂w : ∀ j : ℤ, (j : ℝ) ≠ 2*ω)
    (hβ : ∀ u ∈ s, ∀ t, ContDiffAt ℝ 2 β (transverseSlice t u))
    (hPer : ∀ u ∈ s, Function.Periodic (fun t => β (transverseSlice t u)) (2*Real.pi))
    (hPitch : DiskPeano 2 (fun y => ι (B₀*diskRadiusSquared y/2) - N)
      (MvPolynomial.C ω + MvPolynomial.C ω₂*radiusSquaredPolynomial))
    (hTube : ∀ u ∈ s, u ≠ 0 → ∀ t : ℝ, b (transverseSlice t u) = strength u ∧
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t u) B₀ N)
    (t₁ t₂ : ℝ) :
    diskTaylor (β ∘ transverseSlice t₁) 2 = diskTaylor (β ∘ transverseSlice t₂) 2 := by
  let T := 2*Real.pi
  let : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  obtain ⟨A,D,hA,hV,hD⟩ := betaDiskTraces_of_local_C2 hs hβ hPer
  have hA0 := hA.contDiffAt (hs.mem_nhds h0)
  have hNear : ∀ᶠ u : Transverse in 𝓝 (0 : Transverse), u ∈ s := hs.mem_nhds h0
  have hTrace : ∀ᶠ u : Transverse in 𝓝 (0 : Transverse), ∀ t : ℝ,
      A u (t : AddCircle T) = (β (transverseSlice t u) : ℂ) :=
    hNear.mono (fun _ hu => hV _ hu)
  have hRay (w : Transverse) : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r • w ∈ s := by
    have hc : ContinuousWithinAt (fun r : ℝ => r • w) (Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    exact hc.tendsto.eventually (by simpa only [zero_smul] using hNear)
  have hTheta (w : Transverse) (_hw : w ≠ 0) :
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        D (r • w) (t : AddCircle T) = (fderiv ℝ β (transverseSlice t (r • w)) basisPhi : ℂ) :=
    (hRay w).mono (fun _ hr => hD _ hr)
  have hOnRay (w : Transverse) (hw : w ≠ 0) :
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, b (transverseSlice t (r • w)) = strength (r • w) ∧
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t (r • w)) B₀ N := by
    filter_upwards [hRay w, self_mem_nhdsWithin] with r hr hp t
    exact hTube _ hr (smul_ne_zero (show 0 < r from hp).ne' hw) t
  have hc := boozerBeta_toroidally_constant_of_mhd ω ω₂ hw h₂w hA0 hTrace hTheta hPitch hOnRay
    (t₁ : AddCircle T) (t₂ : AddCircle T)
  let evalReal (t : ℝ) : C(AddCircle T,ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousMap.evalCLM ℝ (t : AddCircle T))
  have hEval (t : ℝ) (k : ℕ) (hk : k ≤ 2) :
      iteratedFDeriv ℝ k (β ∘ transverseSlice t) 0 =
        (evalReal t).compContinuousMultilinearMap (iteratedFDeriv ℝ k A 0) := by
    have he : β ∘ transverseSlice t =ᶠ[𝓝 (0 : Transverse)] evalReal t ∘ A := by
      filter_upwards [hTrace] with u hu
      change β (transverseSlice t u) = (A u (t : AddCircle T)).re
      rw [hu, Complex.ofReal_re]
    rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    exact (evalReal t).iteratedFDeriv_comp_left hA0 (by exact_mod_cast hk)
  have hSame (k : ℕ) (hk : k ≤ 2) :
      iteratedFDeriv ℝ k (β ∘ transverseSlice t₁) 0 =
        iteratedFDeriv ℝ k (β ∘ transverseSlice t₂) 0 := by
    rw [hEval t₁ k hk, hEval t₂ k hk]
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

end

end GarrenBoozer.NearAxis
