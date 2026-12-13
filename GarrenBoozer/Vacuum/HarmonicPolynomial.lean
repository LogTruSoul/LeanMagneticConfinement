import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace GarrenBoozer.Vacuum

open Polynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- After writing a positive-radius modal potential as `R^m P(R²,Z)`, the radial
part of the equation for `P(s,Z)` is `4(s ∂ₛ² + (m+1) ∂ₛ)`. -/
def radialPart (m : ℕ) (p : K[X]) : K[X] :=
  C 4 * (X * p.derivative.derivative + C (m + 1 : K) * p.derivative)

private theorem radial_degree (m : ℕ) (p : K[X]) :
    (radialPart m p).natDegree ≤ p.natDegree - 1 := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_add_le_of_degree_le
  · by_cases h : p.derivative.derivative = 0
    · simp [h]
    rw [natDegree_X_mul h]
    have h1 := natDegree_derivative_le p
    have h2 := natDegree_derivative_le p.derivative
    have h3 : 0 < p.derivative.natDegree :=
      Nat.pos_of_ne_zero (mt derivative_eq_zero.mpr h)
    omega
  · exact (natDegree_C_mul_le _ _).trans (natDegree_derivative_le p)

private theorem radial_of_constant (m : ℕ) (p : K[X]) (h : p.natDegree = 0) :
    radialPart m p = 0 := by
  simp [radialPart, derivative_eq_zero.mpr h]

/-- Cauchy coefficient recurrence in ordinary, non-factorial-normalized powers of `Z`. -/
def cauchyCoefficient (m : ℕ) (f h : K[X]) : ℕ → K[X]
  | 0 => f
  | 1 => h
  | j+2 => C (-1 / ((j : K)+1) / ((j : K)+2)) * radialPart m (cauchyCoefficient m f h j)

private theorem cauchy_degree (m : ℕ) (f h : K[X])
    (hf : f.natDegree ≤ 4) (hh : h.natDegree ≤ 4) (j : ℕ) :
    (cauchyCoefficient m f h j).natDegree ≤ 4 - j/2 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => exact hf
    | 1 => exact hh
    | j+2 =>
      rw [cauchyCoefficient]
      have hi := ih j (by omega)
      have hd := radial_degree m (cauchyCoefficient m f h j)
      have hm := natDegree_C_mul_le
        (-1 / ((j : K)+1) / ((j : K)+2)) (radialPart m (cauchyCoefficient m f h j))
      omega

private theorem cauchy_vanish (m : ℕ) (f h : K[X])
    (hf : f.natDegree ≤ 4) (hh : h.natDegree ≤ 4) {j : ℕ} (hj : 10 ≤ j) :
    cauchyCoefficient m f h j = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = k+2 := ⟨j-2, by omega⟩
  have hd := cauchy_degree m f h hf hh k
  have hz : (cauchyCoefficient m f h k).natDegree = 0 := by omega
  rw [cauchyCoefficient, radial_of_constant m _ hz, mul_zero]

/-- A polynomial solution with prescribed polynomial Cauchy data in `s=R²`. -/
def cauchyPolynomial (m : ℕ) (f h : K[X]) : K[X][X] :=
  ∑ j ∈ Finset.range 10, monomial j (cauchyCoefficient m f h j)

theorem cauchyPolynomial_coeff (m : ℕ) (f h : K[X])
    (hf : f.natDegree ≤ 4) (hh : h.natDegree ≤ 4) (j : ℕ) :
    (cauchyPolynomial m f h).coeff j = cauchyCoefficient m f h j := by
  classical
  unfold cauchyPolynomial
  simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with hj
  · rfl
  · exact (cauchy_vanish m f h hf hh (by omega)).symm

/-- The exact polynomial PDE in squared radius and its two Cauchy data.
The coefficient of the axial second derivative matches the radial operator
on every coefficient, including beyond the support. -/
theorem cauchyPolynomial_harmonic (m : ℕ) (f h : K[X])
    (hf : f.natDegree ≤ 4) (hh : h.natDegree ≤ 4) :
    let P := cauchyPolynomial m f h
    P.coeff 0 = f ∧ P.derivative.coeff 0 = h ∧
      ∀ j, P.derivative.derivative.coeff j = -radialPart m (P.coeff j) := by
  dsimp
  constructor
  · rw [cauchyPolynomial_coeff m f h hf hh, cauchyCoefficient]
  constructor
  · rw [coeff_derivative, cauchyPolynomial_coeff m f h hf hh, cauchyCoefficient]
    simp
  intro j
  rw [coeff_derivative, coeff_derivative, cauchyPolynomial_coeff m f h hf hh,
    cauchyPolynomial_coeff m f h hf hh, cauchyCoefficient]
  push_cast
  have h1 : (j : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have h2 : (j : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j+1)
  have hm : -1 / ((j : K)+1) / ((j : K)+2) * ((j : K)+1+1) * ((j : K)+1) = -1 := by
    field_simp
    ring
  have hC : (C (-1 / ((j : K)+1) / ((j : K)+2)) : K[X]) *
      (C (j : K)+1+1) * (C (j : K)+1) = C (-1 : K) := by
    have hm' := congrArg (C : K →+* K[X]) hm
    simpa using hm'
  calc
    _ = (C (-1 / ((j : K)+1) / ((j : K)+2)) *
          (C (j : K)+1+1) * (C (j : K)+1)) * radialPart m (cauchyCoefficient m f h j) := by
      simp only [C_eq_natCast]
      ring
    _ = _ := by rw [hC]; simp

end

end GarrenBoozer.Vacuum
