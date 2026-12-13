import GarrenBoozer.NearAxis.BetaSolve
import GarrenBoozer.NearAxis.CircularPressure

/-! The magnetic differential operator on the linear and quadratic
poloidal harmonics of the transverse disk. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

/-- A nonzero toroidal mode with poloidal index at most two has both
nonzero transverse rotation factors at the manuscript's nonresonance
conditions. -/
theorem beta_rotation_factors (w : ℝ) (m : ℤ) (hm : m ≠ 0)
    (hw : ∀ j : ℤ, (j : ℝ) ≠ w) (h₂w : ∀ j : ℤ, (j : ℝ) ≠ 2*w) :
    let d := (m : ℂ)*Complex.I
    d ≠ 0 ∧ d^2+(w : ℂ)^2 ≠ 0 ∧ d^2+4*(w : ℂ)^2 ≠ 0 := by
  intro d
  have hd : d ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
  have hds : d^2 = -(m : ℂ)^2 := by
    dsimp [d]
    rw [mul_pow, Complex.I_sq]
    ring
  have hne (k : ℤ) (hk₁ : -2 ≤ k) (hk₂ : k ≤ 2) : (m : ℂ)+(w : ℂ)*(k : ℂ) ≠ 0 := by
    exact_mod_cast (beta_frequency_nonzero w m k hw h₂w hk₁ hk₂ (Or.inl hm))
  have h₁ : (w : ℂ)+(m : ℂ) ≠ 0 := by
    simpa [add_comm] using hne 1 (by decide) (by decide)
  have h₂ : (w : ℂ)-(m : ℂ) ≠ 0 := by
    have h := neg_ne_zero.mpr (hne (-1) (by decide) (by decide))
    convert h using 1
    push_cast
    ring
  have h₃ : 2*(w : ℂ)+(m : ℂ) ≠ 0 := by
    have h := hne 2 (by decide) (by decide)
    convert h using 1
    push_cast
    ring
  have h₄ : 2*(w : ℂ)-(m : ℂ) ≠ 0 := by
    have h := neg_ne_zero.mpr (hne (-2) (by decide) (by decide))
    convert h using 1
    push_cast
    ring
  refine ⟨hd, ?_, ?_⟩
  · rw [hds, show -(m : ℂ)^2+(w : ℂ)^2 = (w-m)*(w+m) by ring]
    exact mul_ne_zero h₂ h₁
  · rw [hds, show -(m : ℂ)^2+4*(w : ℂ)^2 = (2*w-m)*(2*w+m) by ring]
    exact mul_ne_zero h₄ h₃

theorem beta_linear_homogeneous_zero {K : Type*} [Field K] (d w A B : K)
    (hdet : d^2+w^2 ≠ 0) (h₀ : d*A+w*B = 0) (h₁ : d*B-w*A = 0) :
    A = 0 ∧ B = 0 := by
  constructor
  · apply (mul_eq_zero.mp _).resolve_left hdet
    linear_combination d*h₀ - w*h₁
  · apply (mul_eq_zero.mp _).resolve_left hdet
    linear_combination d*h₁ + w*h₀

theorem beta_quadratic_homogeneous_zero {K : Type*} [Field K] (d w A B : K)
    (hdet : d^2+4*w^2 ≠ 0) (h₀ : d*A+w*B = 0) (h₁ : d*B-4*w*A = 0) :
    A = 0 ∧ B = 0 := by
  constructor
  · apply (mul_eq_zero.mp _).resolve_left hdet
    linear_combination d*h₀ - w*h₁
  · apply (mul_eq_zero.mp _).resolve_left hdet
    linear_combination d*h₁ + 4*w*h₀

/-- The homogeneous linear poloidal equation has no solution outside
the two rotation frequencies. -/
theorem beta_linear_polynomial_zero {K : Type*} [Field K] (d w A B : K)
    (hdet : d^2+w^2 ≠ 0)
    (he : C d*(C A*uPoly+C B*vPoly) +
      C w*angularDerivative (C A*uPoly+C B*vPoly) = 0) :
    A = 0 ∧ B = 0 := by
  rw [angularDerivative_linear] at he
  have h₀ := congrArg (eval (![1, 0] : Fin 2 → K)) he
  have h₁ := congrArg (eval (![0, 1] : Fin 2 → K)) he
  simp [uPoly, vPoly] at h₀ h₁
  exact beta_linear_homogeneous_zero d w A B hdet h₀ (by simpa [sub_eq_add_neg] using h₁)

/-- The trace direction and both degree-two poloidal harmonics are
excluded for a nonzero toroidal mode outside the doubled rotation
frequencies. -/
theorem beta_quadratic_polynomial_zero {K : Type*} [Field K] [CharZero K]
    (d w M A B : K) (hd : d ≠ 0) (hdet : d^2+4*w^2 ≠ 0)
    (he : let p : DiskPolynomial K := C M*(uPoly^2+vPoly^2)+C A*(uPoly^2-vPoly^2)+C B*uPoly*vPoly
      C d*p + C w*angularDerivative p = 0) :
    M = 0 ∧ A = 0 ∧ B = 0 := by
  let p := C M*(uPoly^2+vPoly^2)+C A*(uPoly^2-vPoly^2)+C B*uPoly*vPoly
  have hp : p = C (M+A)*uPoly^2+C B*uPoly*vPoly+C (M-A)*vPoly^2 := by
    simp [p]
    ring
  change C d*p+C w*angularDerivative p = 0 at he
  rw [hp, angularDerivative_quadratic] at he
  have h₀ := congrArg (eval (![1, 0] : Fin 2 → K)) he
  have h₁ := congrArg (eval (![0, 1] : Fin 2 → K)) he
  have h₂ := congrArg (eval (![1, 1] : Fin 2 → K)) he
  simp [uPoly, vPoly] at h₀ h₁ h₂
  have hm : d*M = 0 := by linear_combination (h₀+h₁)/2
  have ha : d*A+w*B = 0 := by linear_combination (h₀-h₁)/2
  have hb : d*B-4*w*A = 0 := by linear_combination h₂-h₀-h₁
  exact ⟨(mul_eq_zero.mp hm).resolve_left hd, beta_quadratic_homogeneous_zero d w A B hdet ha hb⟩

end GarrenBoozer.NearAxis
