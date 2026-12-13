import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial

/-! Finite Taylor extraction on punctured radial rays. The substitution of an
exact residual of zero can be made before or after taking its Peano expansion. -/

namespace GarrenBoozer.NearAxis

open Asymptotics Filter Set Polynomial
open scoped Topology BigOperators Nat

/-- Local finite-order Taylor expansion for an actual function. The hypotheses
are finite differentiability at the expansion point in the neighborhood sense. -/
theorem radialTaylor_littleO_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (hf : ContDiffAt ℝ n f 0) :
    (fun r ↦ f r - ∑ k ∈ Finset.range (n + 1), r ^ k • ((k ! : ℝ)⁻¹ • iteratedDeriv k f 0))
      =o[𝓝[>] (0 : ℝ)] fun r ↦ r ^ n := by
  obtain ⟨U, hU, hUf⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hx : (0 : ℝ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  have hC : Convex ℝ (Metric.ball (0 : ℝ) ε) := convex_ball _ _
  have hUD : UniqueDiffOn ℝ (Metric.ball (0 : ℝ) ε) := Metric.isOpen_ball.uniqueDiffOn
  have hT := taylor_isLittleO (n := n) hC hx (hUf.mono hball)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hε)] at hT
  have hT' := hT.mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  refine hT'.congr (fun r ↦ ?_) (by simp)
  rw [taylor_within_apply]
  simp only [sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkR : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hkN
  rw [iteratedDerivWithin_eq_iteratedDeriv hUD (hf.of_le hkR) hx, smul_smul, mul_comm]

theorem polynomial_eq_zero_of_radial_isLittleO {p : Polynomial ℝ} {n : ℕ}
    (hp : p.natDegree ≤ n) (h : (fun r ↦ p.eval r) =o[𝓝[>] (0 : ℝ)] fun r ↦ r ^ n) : p = 0 := by
  by_contra hp₀
  let j := p.natTrailingDegree
  have hj : j ≤ n := p.natTrailingDegree_le_natDegree.trans hp
  obtain ⟨q, hq⟩ := X_pow_dvd_iff.mpr
    (fun _ hk ↦ coeff_eq_zero_of_lt_natTrailingDegree (p := p) (n := _) (show _ < j from hk))
  have hlead : q.eval 0 = p.trailingCoeff := by
    change q.eval 0 = p.coeff j
    rw [hq, ← coeff_zero_eq_eval_zero]
    simpa using (coeff_X_pow_mul q j 0).symm
  have hrel : (fun r : ℝ ↦ r ^ n) =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ j := by
    rcases eq_or_lt_of_le hj with rfl | hj'
    · exact isBigO_refl _ _
    · exact (isLittleO_pow_pow hj').isBigO.mono nhdsWithin_le_nhds
  have hsm : (fun r : ℝ ↦ r ^ j * q.eval r) =o[𝓝[>] (0 : ℝ)] fun r ↦ r ^ j := by
    have h' := h.trans_isBigO hrel
    rw [hq] at h'
    simpa only [eval_mul, eval_pow, eval_X] using h'
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hne : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ^ j ≠ 0 :=
    hpos.mono fun _ hr ↦ pow_ne_zero _ (ne_of_gt hr)
  have hqSmall : (fun r ↦ q.eval r) =o[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    refine ((isLittleO_mul_iff_isLittleO_div hne).mp hsm).congr' EventuallyEq.rfl ?_
    exact hne.mono fun _ hr ↦ div_self hr
  have hqLimit := (isLittleO_one_iff ℝ).mp hqSmall
  have hqCont : Tendsto (fun r ↦ q.eval r) (𝓝[>] (0 : ℝ)) (𝓝 (q.eval 0)) :=
    (Polynomial.continuous q).continuousAt.continuousWithinAt
  have hzero := tendsto_nhds_unique hqCont hqLimit
  exact (trailingCoeff_ne_zero.mpr hp₀) (hlead ▸ hzero)

theorem polynomial_eq_zero_of_vanishing_radial_residual {f : ℝ → ℝ}
    {p : Polynomial ℝ} {n : ℕ} (hp : p.natDegree ≤ n)
    (h : (fun r ↦ f r - p.eval r) =o[𝓝[>] (0 : ℝ)] fun r ↦ r ^ n)
    (hz : f =ᶠ[𝓝[>] (0 : ℝ)] 0) : p = 0 := by
  apply polynomial_eq_zero_of_radial_isLittleO hp
  refine h.neg_left.congr' ?_ EventuallyEq.rfl
  exact hz.mono fun r hr ↦ by simp [show f r = 0 from hr]

/-- Bounded linear testing preserves the Peano remainder and maps each
coefficient independently. The test can be a weak toroidal pairing. -/
theorem radialTaylor_apply_continuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} {c : ℕ → E} {n : ℕ}
    (h : (fun r ↦ f r - ∑ k ∈ Finset.range (n + 1), r ^ k • c k)
      =o[𝓝[>] (0 : ℝ)] fun r ↦ r ^ n) :
    (fun r ↦ L (f r) - ∑ k ∈ Finset.range (n + 1), r ^ k • L (c k))
      =o[𝓝[>] (0 : ℝ)] fun r ↦ r ^ n := by
  have hmap := (L.isBigO_comp _ (𝓝[>] (0 : ℝ))).trans_isLittleO h
  simpa only [map_sub, map_sum, map_smul] using hmap

end GarrenBoozer.NearAxis
