import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace GarrenBoozer

open Set

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Local finite-order chain rule for a continuous linear restriction.
The smoothness hypothesis is only at the original spatial point. -/
theorem iteratedFDeriv_comp_linear_at (L : U →L[ℝ] V) {f : V → W} {x : U} (n : ℕ)
    (hf : ContDiffAt ℝ n f (L x)) :
    iteratedFDeriv ℝ n (f ∘ L) x =
      (iteratedFDeriv ℝ n f (L x)).compContinuousLinearMap (fun _ => L) := by
  have hComp : ContDiffAt ℝ n (f ∘ L) x := hf.comp x L.contDiff.contDiffAt
  obtain ⟨U,hU,hUReg⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hU
  let V₀ := Metric.ball (L x) ε
  have hOpen : IsOpen V₀ := Metric.isOpen_ball
  have hMem : L x ∈ V₀ := Metric.mem_ball_self hε
  have hPre : UniqueDiffOn ℝ (L ⁻¹' V₀) := (hOpen.preimage L.continuous).uniqueDiffOn
  have h := L.iteratedFDerivWithin_comp_right (hUReg.mono hBall) hOpen.uniqueDiffOn hPre hMem
    (le_rfl : (n : WithTop ℕ∞) ≤ n)
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv hPre hComp hMem,
    iteratedFDerivWithin_eq_iteratedFDeriv hOpen.uniqueDiffOn hf hMem] at h

/-- A fixed directional derivative can be put in the final slot of the
genuine next-order spatial derivative. -/
theorem iteratedFDeriv_directional_at {f : V → W} {x : V} (w : V) (n : ℕ)
    (hf : ContDiffAt ℝ (n+1 : ℕ) f x) (v : Fin n → V) :
    iteratedFDeriv ℝ n (fun t => fderiv ℝ f t w) x v =
      iteratedFDeriv ℝ (n+1) f x (Fin.snoc v w) := by
  let E : (V →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W w
  have hD : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right (by push_cast; rfl)
  change iteratedFDeriv ℝ n (E ∘ fderiv ℝ f) x v = _
  rw [E.iteratedFDeriv_comp_left hD le_rfl, iteratedFDeriv_succ_apply_right]
  simp [E]

theorem iteratedFDeriv_sub_constant_at {f : V → W} {x : V} (c : W)
    {n : ℕ} (hn : n ≠ 0) (hf : ContDiffAt ℝ n f x) :
    iteratedFDeriv ℝ n (fun t => f t-c) x = iteratedFDeriv ℝ n f x := by
  change iteratedFDeriv ℝ n (f - fun _ => c) x = iteratedFDeriv ℝ n f x
  rw [iteratedFDeriv_sub_apply hf contDiffAt_const, iteratedFDeriv_const_of_ne hn, Pi.zero_apply, sub_zero]

end GarrenBoozer
