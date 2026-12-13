import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GarrenBoozer

open scoped InnerProductSpace

/-- A nonzero complex covector represented by `v` takes the value `b` at the
minimum-norm vector `(b / ‖v‖²) • v`. -/
theorem single_constraint_minimum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) (hv : v ≠ 0) (b : ℂ) :
    let w := (b / ((‖v‖^2 : ℝ) : ℂ)) • v
    ⟪v, w⟫_ℂ = b ∧ ‖w‖^2 = Complex.normSq b / ‖v‖^2 ∧
      ∀ z : E, ⟪v,z⟫_ℂ = b → ‖w‖^2 ≤ ‖z‖^2 := by
  let w := (b / ((‖v‖^2 : ℝ) : ℂ)) • v
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv2 : 0 < ‖v‖^2 := by positivity
  have hv2c : ((‖v‖^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv2.ne'
  have h1 : ⟪v,w⟫_ℂ = b := by
    rw [show w = (b / ((‖v‖^2 : ℝ) : ℂ)) • v from rfl, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simpa using div_mul_cancel₀ b hv2c
  have h2 : ‖w‖^2 = Complex.normSq b / ‖v‖^2 := by
    dsimp [w]
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv2.le,
      Complex.normSq_eq_norm_sq]
    field_simp
  refine ⟨h1,h2,?_⟩
  intro z hz
  rw [h2, div_le_iff₀ hv2, Complex.normSq_eq_norm_sq]
  have hcs : ‖b‖ ≤ ‖v‖*‖z‖ := hz ▸ norm_inner_le_norm v z
  calc
    ‖b‖^2 ≤ (‖v‖*‖z‖)^2 := by gcongr
    _ = _ := by ring

end GarrenBoozer
