import GarrenBoozer.Vacuum.HarmonicRealization
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv

namespace GarrenBoozer.Vacuum

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- Partial differentiation in the coefficient variable of a bivariate polynomial. -/
def partialR (U : K[X][X]) : K[X][X] :=
  AddMonoidAlgebra.ofCoeff <|
    Finsupp.mapRange derivative derivative_zero (U : AddMonoidAlgebra K[X] ℕ).coeff

@[simp] theorem coeff_partialR (U : K[X][X]) (j : ℕ) :
    (partialR U).coeff j = (U.coeff j).derivative :=
  Finsupp.mapRange_apply (hf := derivative_zero)

private theorem partialR_add (U V : K[X][X]) : partialR (U+V) = partialR U + partialR V := by
  ext n
  simp [derivative_add]

private theorem partialR_monomial (j : ℕ) (p : K[X]) :
    partialR (monomial j p) = monomial j p.derivative := by
  ext n
  by_cases h : j = n
  · subst n; simp
  · simp [coeff_monomial, h]

private theorem partialR_eval (U : K[X][X]) (z : K) :
    (partialR U).eval (C z) = (U.eval (C z)).derivative := by
  induction U using Polynomial.induction_on' with
  | add p q hp hq => simp [partialR_add, derivative_add, hp, hq]
  | monomial j p =>
    simp only [partialR_monomial, eval_monomial, ← C_pow, derivative_mul, derivative_C,
      mul_zero, add_zero]

/-- Evaluation of the modal polynomial satisfies ordinary differentiation
in the physical coordinates. -/
theorem eval_partialR (U : ℂ[X][X]) (r z : ℂ) :
    deriv (fun R => U.evalEval R z) r = (partialR U).evalEval r z := by
  simp [evalEval, partialR_eval]

theorem eval_partialZ (U : ℂ[X][X]) (r z : ℂ) :
    deriv (fun Z => U.evalEval r Z) z = U.derivative.evalEval r z := by
  simpa [map_evalRingHom_eval, derivative_map] using ((U.map (evalRingHom r)).hasDerivAt z).deriv

def modalPde (m : ℕ) (U : K[X][X]) : Prop :=
  ∀ j, let p := U.coeff j
    X^2*(p.derivative.derivative + U.derivative.derivative.coeff j) +
      X*p.derivative - C ((m : K)^2)*p = 0

/-- The exact local modal vacuum PDE, proved by evaluating the polynomial identity.
Here the derivatives are complex derivatives of the polynomial extension. -/
theorem eval_modalPde (m : ℕ) (U : ℂ[X][X]) (h : modalPde m U)
    (r z : ℂ) (hr : r ≠ 0) :
    let F := fun R Z => U.evalEval R Z
    deriv (fun R => deriv (fun R' => F R' z) R) r +
      deriv (fun R => F R z) r / r +
      deriv (fun Z => deriv (fun Z' => F r Z') Z) z -
      (m : ℂ)^2 * F r z / r^2 = 0 := by
  have hp : C (X^2 : ℂ[X]) * (partialR (partialR U) + U.derivative.derivative) +
      C (X : ℂ[X]) * partialR U - C (C ((m : ℂ)^2)) * U = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    simpa only [coeff_sub, coeff_add, coeff_C_mul, coeff_zero, coeff_partialR] using h j
  have ht := congrArg (evalEvalRingHom r z) hp
  simp only [coe_evalEvalRingHom, evalEval_zero, evalEval_sub, evalEval_mul,
    evalEval_add, evalEval_C, eval_X, eval_pow, eval_C] at ht
  dsimp
  simp_rw [eval_partialR, eval_partialZ]
  field_simp
  linear_combination ht

theorem hasDerivAt_partialR_real (U : ℂ[X][X]) (r z : ℝ) :
    HasDerivAt (fun R : ℝ => U.evalEval (R : ℂ) (z : ℂ))
      ((partialR U).evalEval (r : ℂ) (z : ℂ)) r := by
  simpa only [evalEval, partialR_eval] using
    ((U.eval (C (z : ℂ))).hasDerivAt (r : ℂ)).comp_ofReal

theorem hasDerivAt_partialZ_real (U : ℂ[X][X]) (r z : ℝ) :
    HasDerivAt (fun Z : ℝ => U.evalEval (r : ℂ) (Z : ℂ))
      (U.derivative.evalEval (r : ℂ) (z : ℂ)) z := by
  simpa [map_evalRingHom_eval, derivative_map] using
    ((U.map (evalRingHom (r : ℂ))).hasDerivAt (z : ℂ)).comp_ofReal

theorem eval_partialR_real (U : ℂ[X][X]) (r z : ℝ) :
    deriv (fun R : ℝ => U.evalEval (R : ℂ) (z : ℂ)) r =
      (partialR U).evalEval (r : ℂ) (z : ℂ) :=
  (hasDerivAt_partialR_real U r z).deriv

theorem eval_partialZ_real (U : ℂ[X][X]) (r z : ℝ) :
    deriv (fun Z : ℝ => U.evalEval (r : ℂ) (Z : ℂ)) z =
      U.derivative.evalEval (r : ℂ) (z : ℂ) :=
  (hasDerivAt_partialZ_real U r z).deriv

/-- On the real meridional plane this is an actual differential identity
for the evaluated complex Fourier coefficient. -/
theorem eval_modalPde_real (m : ℕ) (U : ℂ[X][X]) (h : modalPde m U)
    (r z : ℝ) (hr : r ≠ 0) :
    let F := fun R Z : ℝ => U.evalEval (R : ℂ) (Z : ℂ)
    deriv (fun R => deriv (fun R' => F R' z) R) r +
      deriv (fun R => F R z) r / (r : ℂ) +
      deriv (fun Z => deriv (fun Z' => F r Z') Z) z -
      (m : ℂ)^2 * F r z / (r : ℂ)^2 = 0 := by
  have hC := eval_modalPde m U h (r : ℂ) (z : ℂ) (Complex.ofReal_ne_zero.mpr hr)
  dsimp only at hC ⊢
  simp_rw [eval_partialR, eval_partialZ] at hC
  simpa only [eval_partialR_real, eval_partialZ_real] using hC

end
end GarrenBoozer.Vacuum
