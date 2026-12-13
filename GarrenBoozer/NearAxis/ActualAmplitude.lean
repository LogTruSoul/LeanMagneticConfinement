import GarrenBoozer.NearAxis.AmplitudeTruncation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Taking the first two variations of a real-parameter family is
compatible with the exact amplitude ring, with the quadratic coefficient
equal to half the second variation. -/

namespace GarrenBoozer.NearAxis

open Filter
open scoped Topology

noncomputable section

/-- Complex-valued functions that are twice continuously differentiable
near the reference value of the real family parameter. -/
def parameterFunctions (δ : ℝ) : Subring (ℝ → ℂ) where
  carrier := {f | ContDiffAt ℝ 2 f δ}
  zero_mem' := by
    change ContDiffAt ℝ 2 (fun _ : ℝ => (0 : ℂ)) δ
    exact contDiffAt_const
  one_mem' := by
    change ContDiffAt ℝ 2 (fun _ : ℝ => (1 : ℂ)) δ
    exact contDiffAt_const
  add_mem' := by
    intro f g hf hg
    exact (show ContDiffAt ℝ 2 f δ from hf).add (show ContDiffAt ℝ 2 g δ from hg)
  neg_mem' := by
    intro f hf
    exact (show ContDiffAt ℝ 2 f δ from hf).neg
  mul_mem' := by
    intro f g hf hg
    exact (show ContDiffAt ℝ 2 f δ from hf).mul (show ContDiffAt ℝ 2 g δ from hg)

def parameterAmplitude (δ : ℝ) : parameterFunctions δ →+* AmplitudeTwo ℂ where
  toFun f := ⟨f.1 δ, deriv f.1 δ, (iteratedDeriv 2 f.1 δ)/2⟩
  map_zero' := by
    ext
    · rfl
    · exact deriv_const δ (0 : ℂ)
    · change iteratedDeriv 2 (fun _ : ℝ => (0 : ℂ)) δ / 2 = 0
      simp [iteratedDeriv_const]
  map_one' := by
    ext
    · rfl
    · exact deriv_const δ (1 : ℂ)
    · change iteratedDeriv 2 (fun _ : ℝ => (1 : ℂ)) δ / 2 = 0
      simp [iteratedDeriv_const]
  map_add' f g := by
    have hf : ContDiffAt ℝ 2 f.1 δ := f.2
    have hg : ContDiffAt ℝ 2 g.1 δ := g.2
    ext
    · rfl
    · change deriv (f.1+g.1) δ = deriv f.1 δ + deriv g.1 δ
      exact deriv_add (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
    · change iteratedDeriv 2 (f.1+g.1) δ/2 =
        iteratedDeriv 2 f.1 δ/2+iteratedDeriv 2 g.1 δ/2
      rw [iteratedDeriv_add hf hg]
      ring
  map_mul' f g := by
    have hf : ContDiffAt ℝ 2 f.1 δ := f.2
    have hg : ContDiffAt ℝ 2 g.1 δ := g.2
    ext
    · rfl
    · change deriv (f.1*g.1) δ = f.1 δ * deriv g.1 δ + deriv f.1 δ * g.1 δ
      simpa only [add_comm] using deriv_mul (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
    · change iteratedDeriv 2 (f.1*g.1) δ / 2 = f.1 δ * (iteratedDeriv 2 g.1 δ / 2) +
        deriv f.1 δ * deriv g.1 δ + (iteratedDeriv 2 f.1 δ / 2) * g.1 δ
      rw [iteratedDeriv_mul hf hg]
      norm_num [Finset.sum_range_succ, iteratedDeriv_one]
      ring

theorem parameterAmplitude_eventuallyEq {δ : ℝ} {f g : parameterFunctions δ}
    (h : f.1 =ᶠ[𝓝 δ] g.1) : parameterAmplitude δ f = parameterAmplitude δ g := by
  ext
  · exact h.eq_of_nhds
  · exact h.deriv_eq
  · change iteratedDeriv (1+1) f.1 δ / 2 = iteratedDeriv (1+1) g.1 δ / 2
    simp only [iteratedDeriv_succ' (n := 1), iteratedDeriv_one, h.deriv.deriv_eq]

theorem parameterAmplitude_of_vanishing {δ : ℝ} {f : parameterFunctions δ}
    (h : f.1 =ᶠ[𝓝 δ] 0) : parameterAmplitude δ f = 0 := by
  rw [parameterAmplitude_eventuallyEq (g := 0) h, map_zero]

end

end GarrenBoozer.NearAxis
