import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace GarrenBoozer.NearAxis

open Polynomial

variable {R : Type*} [CommRing R]

/-- Toroidal differentiation of a single-harmonic amplitude variable
`e = δ * exp(imφ)`, with `d = im`. -/
noncomputable def modeDerivative (d : R) (p : R[X]) : R[X] :=
  C d * (X*p.derivative)

theorem coeff_modeDerivative (d : R) (p : R[X]) (k : ℕ) :
    (modeDerivative d p).coeff k = (k : R)*d*p.coeff k := by
  cases k with
  | zero => simp [modeDerivative]
  | succ k =>
    rw [modeDerivative, coeff_C_mul, coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring

theorem modeDerivative_product (d : R) (p q : R[X]) :
    modeDerivative d (p*q) = modeDerivative d p*q+p*modeDerivative d q := by
  unfold modeDerivative
  rw [derivative_mul]
  ring

/-- The first and doubled harmonics have multipliers `d` and `2d`. -/
theorem modeDerivative_first_second (d : R) (p : R[X]) :
    (modeDerivative d p).coeff 1 = d*p.coeff 1 ∧
      (modeDerivative d p).coeff 2 = (2*d)*p.coeff 2 := by
  rw [coeff_modeDerivative, coeff_modeDerivative]
  simp

/-- Unlike the transverse derivative, this toroidal derivative preserves
agreement through a fixed degree in the amplitude. -/
theorem modeDerivative_congr_coeff (d : R) {p q : R[X]} {n : ℕ}
    (h : ∀ k ≤ n, p.coeff k = q.coeff k) :
    ∀ k ≤ n, (modeDerivative d p).coeff k = (modeDerivative d q).coeff k := by
  intro k hk
  simp only [coeff_modeDerivative, h k hk]

/-- The second amplitude coefficient of a product contains exactly one
quadratic contribution from its two linear coefficients. -/
theorem coeff_one_product (p q : R[X]) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1+p.coeff 1*q.coeff 0 := by
  have h : Finset.antidiagonal 1 = {(0,1),(1,0)} := by decide
  rw [coeff_mul,h]
  simp

theorem coeff_two_product (p q : R[X]) :
    (p*q).coeff 2 = p.coeff 0*q.coeff 2 + p.coeff 1*q.coeff 1 + p.coeff 2*q.coeff 0 := by
  have h : Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} := by decide
  rw [coeff_mul,h]
  simp
  ring

/-- Inverse through quadratic amplitude order, valid when the constant
term is a unit. -/
noncomputable def inverseAmplitudeTwo {K : Type*} [Field K] (p : K[X]) : K[X] :=
  monomial 0 (p.coeff 0)⁻¹ + monomial 1 (-(p.coeff 1)/(p.coeff 0)^2) +
    monomial 2 ((p.coeff 1)^2/(p.coeff 0)^3-p.coeff 2/(p.coeff 0)^2)

theorem inverseAmplitudeTwo_correct {K : Type*} [Field K] (p : K[X]) (h : p.coeff 0 ≠ 0) :
    (p*inverseAmplitudeTwo p).coeff 0 = 1 ∧
      (p*inverseAmplitudeTwo p).coeff 1 = 0 ∧ (p*inverseAmplitudeTwo p).coeff 2 = 0 := by
  rw [mul_coeff_zero, coeff_one_product, coeff_two_product]
  simp [inverseAmplitudeTwo, coeff_monomial, h]
  constructor <;> field_simp <;> ring

end GarrenBoozer.NearAxis
