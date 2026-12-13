import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

namespace GarrenBoozer.NearAxis

open Filter
open scoped Topology

private theorem integer_ne_of_unit_interval {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1)
    (j : ℤ) : (j : ℝ) ≠ x := by
  intro he
  have hjR : 0 < (j : ℝ) := by rwa [he]
  have hj : 0 < j := by exact_mod_cast hjR
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
  linarith

/-- The pressure branch's nonresonance of the magnetic differential
equation persists for nearby members of a continuous parameter family. -/
theorem beta_nonresonant_near_circular_pressure {w : ℝ → ℝ} {δ : ℝ}
    (hw : ContinuousAt w δ) (h₀ : w δ = 1/3) :
    ∀ᶠ t in 𝓝 δ, (∀ j : ℤ, (j : ℝ) ≠ w t) ∧ (∀ j : ℤ, (j : ℝ) ≠ 2*w t) := by
  have h := hw.tendsto.eventually
    (Ioo_mem_nhds (show 0 < w δ by rw [h₀]; norm_num)
      (show w δ < (1/2 : ℝ) by rw [h₀]; norm_num))
  filter_upwards [h] with t ht
  have hp : 0 < w t ∧ w t < (1/2 : ℝ) := ht
  exact ⟨integer_ne_of_unit_interval hp.1 (by linarith [hp.2]),
    integer_ne_of_unit_interval (by linarith [hp.1]) (by linarith [hp.2])⟩

/-- At transverse degrees at most two the poloidal indices are
0, ±1 and ±2. These are the precise non-resonance conditions on w. -/
theorem beta_frequency_nonzero (w : ℝ) (m k : ℤ)
    (hw : ∀ j : ℤ, (j : ℝ) ≠ w) (h2w : ∀ j : ℤ, (j : ℝ) ≠ 2*w)
    (hk₁ : -2 ≤ k) (hk₂ : k ≤ 2) (hmode : m ≠ 0 ∨ k ≠ 0) :
    (m : ℝ)+w*(k : ℝ) ≠ 0 := by
  intro h
  have hk : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · apply h2w m
    push_cast at h
    linarith
  · apply hw m
    push_cast at h
    linarith
  · have hm : m = 0 := by exact_mod_cast (show (m : ℝ) = 0 by simpa using h)
    simp [hm] at hmode
  · apply hw (-m)
    push_cast
    push_cast at h
    linarith
  · apply h2w (-m)
    push_cast
    push_cast at h
    linarith

/-- Uniqueness of the zero-mean homogeneous magnetic differential solution
at the retained radial orders, at the level of its Fourier coefficients. -/
theorem beta_homogeneous_fourier_zero (w : ℝ)
    (hw : ∀ j : ℤ, (j : ℝ) ≠ w) (h2w : ∀ j : ℤ, (j : ℝ) ≠ 2*w)
    (β : ℤ → ℤ → ℂ) (hmean : β 0 0 = 0)
    (heq : ∀ m k : ℤ, (((m : ℝ)+w*(k : ℝ) : ℝ) : ℂ)*Complex.I*β m k = 0) :
    ∀ m k : ℤ, -2 ≤ k → k ≤ 2 → β m k = 0 := by
  intro m k hk₁ hk₂
  by_cases h : m = 0 ∧ k = 0
  · simpa [h.1,h.2] using hmean
  have hmode : m ≠ 0 ∨ k ≠ 0 := by
    by_cases hm : m = 0
    · exact Or.inr fun hk => h ⟨hm,hk⟩
    · exact Or.inl hm
  have ht := beta_frequency_nonzero w m k hw h2w hk₁ hk₂ hmode
  have ht' := Complex.ofReal_ne_zero.mpr ht
  exact (mul_eq_zero.mp (heq m k)).resolve_left (mul_ne_zero ht' Complex.I_ne_zero)

end GarrenBoozer.NearAxis
