import GarrenBoozer.NearAxis.ToroidalTaylor

/-! Each transverse coefficient depends continuously and linearly on the
finitely many spatial derivative evaluations occurring in its formula.
Hence extracting it preserves the finite differentiability in the family
parameter supplied in the spatial derivative norms. -/

namespace GarrenBoozer.NearAxis

open Filter MvPolynomial
open scoped BigOperators Topology Nat

noncomputable section

theorem contDiffAt_diskTaylor_parameter {F : ℝ → Transverse → ℝ}
    {δ : ℝ} {n : ℕ} {j : WithTop ℕ∞} (α : Fin 2 →₀ ℕ)
    (h : ∀ k ≤ n, ContDiffAt ℝ j (fun s : ℝ => iteratedFDeriv ℝ k (F s) 0) δ) :
    ContDiffAt ℝ j (fun s : ℝ => (diskTaylor (F s) n).coeff α) δ := by
  simp only [coeff_diskTaylor_formula]
  apply ContDiffAt.sum
  intro k hk
  apply ContDiffAt.sum
  intro index _
  let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Transverse) ℝ
    (fun i => Pi.single (index i) 1)
  have hₖ := E.contDiff.contDiffAt.comp δ (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  exact (contDiffAt_const.mul hₖ).mul contDiffAt_const

theorem hasDerivAt_diskTaylor_parameter {F : ℝ → Transverse → ℝ} {F₁ : Transverse → ℝ}
    {δ : ℝ} {n : ℕ} (α : Fin 2 →₀ ℕ)
    (h : ∀ k ≤ n, HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k (F s) 0)
      (iteratedFDeriv ℝ k F₁ 0) δ) :
    HasDerivAt (fun s : ℝ => (diskTaylor (F s) n).coeff α) ((diskTaylor F₁ n).coeff α) δ := by
  simp only [coeff_diskTaylor_formula]
  apply HasDerivAt.fun_sum
  intro k hk
  apply HasDerivAt.fun_sum
  intro index _
  let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Transverse) ℝ
    (fun i => Pi.single (index i) 1)
  have hₖ := E.hasFDerivAt.comp_hasDerivAt δ (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  exact (hₖ.const_mul ((k ! : ℝ)⁻¹)).mul_const _

theorem secondDeriv_diskTaylor_parameter {F F₁ : ℝ → Transverse → ℝ} {F₂ : Transverse → ℝ}
    {δ : ℝ} {n : ℕ} (α : Fin 2 →₀ ℕ)
    (h₁ : ∀ᶠ s : ℝ in 𝓝 δ, ∀ k ≤ n,
      HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k (F t) 0) (iteratedFDeriv ℝ k (F₁ s) 0) s)
    (h₂ : ∀ k ≤ n, HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k (F₁ s) 0)
      (iteratedFDeriv ℝ k F₂ 0) δ) :
    iteratedDeriv 2 (fun s : ℝ => (diskTaylor (F s) n).coeff α) δ = (diskTaylor F₂ n).coeff α := by
  have hFirst : deriv (fun s : ℝ => (diskTaylor (F s) n).coeff α) =ᶠ[𝓝 δ]
      fun s : ℝ => (diskTaylor (F₁ s) n).coeff α := by
    filter_upwards [h₁] with s hs
    exact (hasDerivAt_diskTaylor_parameter α hs).deriv
  have hSecond := hasDerivAt_diskTaylor_parameter α h₂
  change iteratedDeriv (1 + 1) (fun s : ℝ => (diskTaylor (F s) n).coeff α) δ = _
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  exact (hSecond.congr_of_eventuallyEq hFirst).deriv

end

end GarrenBoozer.NearAxis
