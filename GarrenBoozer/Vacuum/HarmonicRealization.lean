import GarrenBoozer.Vacuum.HarmonicPolynomial
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination

namespace GarrenBoozer.Vacuum

open Polynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Convert a radial polynomial in squared radius to a radial polynomial in `R`. -/
def toRadius (m : ℕ) (p : K[X]) : K[X] := X^m * p.comp (X^2)

omit [CharZero K] in
theorem toRadius_radial (m : ℕ) (hm : 2 ≤ m) (p : K[X]) :
    let u := toRadius m p
    X^2*u.derivative.derivative + X*u.derivative - C ((m : K)^2)*u =
      X^2 * toRadius m (radialPart m p) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = k+2 := ⟨m-2, by omega⟩
  have h1 : k+2-1 = k+1 := by omega
  have h2 : k+1-1 = k := by omega
  dsimp [toRadius, radialPart]
  simp only [derivative_add, derivative_mul, derivative_comp,
    derivative_X_pow, derivative_C, zero_mul, derivative_X, zero_add,
    C_pow, h1, h2, Nat.cast_add, Nat.cast_ofNat, add_comp, mul_comp, C_comp, X_comp,
    show (2:ℕ)-1 = 1 by decide, pow_one, mul_one]
  simp only [pow_add, pow_one]
  norm_num [map_add]
  rw [show (C (2 : K) : K[X]) = 2 from C_eq_natCast 2,
    show (C (4 : K) : K[X]) = 4 from C_eq_natCast 4]
  ring

private def boundary (m : ℕ) (p : K[X]) : K[X] := (toRadius m p).taylor 1

omit [CharZero K] in
private theorem boundary_add (m : ℕ) (p q : K[X]) :
    boundary m (p+q) = boundary m p + boundary m q := by
  simp [boundary, toRadius, add_comp, mul_add]

omit [CharZero K] in
private theorem boundary_C_mul (m : ℕ) (a : K) (p : K[X]) :
    boundary m (C a * p) = C a * boundary m p := by
  simp [boundary, toRadius, mul_left_comm, taylor_mul]

omit [CharZero K] in
private theorem boundary_basis (m n : ℕ) :
    boundary m ((X - C (1 : K))^n) =
      ((X+C (1 : K))^m * (X+C (2 : K))^n) * X^n := by
  simp [boundary, toRadius, pow_comp, sub_comp, taylor_mul, taylor_pow]
  have h : ((X+1 : K[X])^2 - 1) = (X+2)*X := by ring
  rw [h, mul_pow, ← mul_assoc]
  rw [show (C (2 : K) : K[X]) = 2 from C_eq_natCast 2]

omit [CharZero K] in
private theorem boundary_basis_coeff (m n i : ℕ) (hi : i ≤ n) :
    (boundary m ((X-C (1 : K))^n)).coeff i = if i = n then (2 : K)^n else 0 := by
  rw [boundary_basis, coeff_mul_X_pow']
  rcases hi.eq_or_lt with rfl | hlt
  · simp [coeff_zero_eq_eval_zero]
  · simp [show ¬n ≤ i by omega, hlt.ne]

/-- Prescribe arbitrary finite Taylor coefficients in physical radius `R=1+ξ`
using Cauchy data of degree at most `n` in squared radius. -/
theorem interpolate_radial_boundary (m : ℕ) (a : ℕ → K) (n : ℕ) :
    ∃ p : K[X], p.natDegree ≤ n ∧ ∀ i ≤ n, (boundary m p).coeff i = a i := by
  induction n with
  | zero =>
    refine ⟨C (a 0), by simp, ?_⟩
    intro i hi
    have hi' : i = 0 := by omega
    subst i
    simp [boundary, toRadius, taylor_mul, coeff_zero_eq_eval_zero]
  | succ n ih =>
    obtain ⟨p,hp,ha⟩ := ih
    let q : K[X] := (X - C (1 : K))^(n+1)
    let b : K := (a (n+1) - (boundary m p).coeff (n+1)) / 2^(n+1)
    have hq : q.natDegree ≤ n+1 := by
      dsimp [q]
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    refine ⟨p+C b*q, natDegree_add_le_of_degree_le (by omega)
      ((natDegree_C_mul_le _ _).trans hq), ?_⟩
    intro i hi
    rw [boundary_add, boundary_C_mul, coeff_add, coeff_C_mul, boundary_basis_coeff m (n+1) i hi]
    rcases hi.eq_or_lt with rfl | hlt
    · have hn : (2 : K)^(n+1) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [ite_eq_left rfl]
      dsimp [b]
      rw [div_mul_cancel₀ _ hn]
      ring
    · simp [hlt.ne, ha i (by omega)]

/-- A modal harmonic polynomial with the physical radial Taylor data on `Z=0`.
The two derivative operators are ordinary polynomial derivatives in `R` and `Z`. -/
theorem exists_modal_harmonicPolynomial (m : ℕ) (hm : 2 ≤ m) (f h : ℕ → K) :
    ∃ U : K[X][X],
      (∀ i ≤ 4, ((U.coeff 0).taylor 1).coeff i = f i) ∧
      (∀ i ≤ 3, ((U.derivative.coeff 0).taylor 1).coeff i = h i) ∧
      ∀ j, let p := U.coeff j
        X^2*(p.derivative.derivative + U.derivative.derivative.coeff j) +
          X*p.derivative - C ((m : K)^2)*p = 0 := by
  obtain ⟨F,hF,hf⟩ := interpolate_radial_boundary m f 4
  obtain ⟨G,hG,hg⟩ := interpolate_radial_boundary m h 3
  let P := cauchyPolynomial m F G
  let U := ∑ j ∈ Finset.range 10, monomial j (toRadius m (P.coeff j))
  have hU (j : ℕ) : U.coeff j = toRadius m (P.coeff j) := by
    classical
    simp only [U, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with hj
    · rfl
    · have hz : P.coeff j = 0 := by
        simp [P, cauchyPolynomial, coeff_monomial, Finsupp.single_apply, hj]
      simp [hz, toRadius]
  obtain ⟨p0,p1,hP⟩ := cauchyPolynomial_harmonic m F G hF (by omega)
  refine ⟨U,?_,?_,?_⟩
  · intro i hi
    simpa [hU, show P.coeff 0 = F from p0, boundary] using hf i hi
  · intro i hi
    have p1' : P.coeff 1 = G := by
      simpa [coeff_derivative] using p1
    simpa [coeff_derivative, hU, p1', boundary] using hg i hi
  · intro j
    dsimp
    have hh : U.derivative.derivative.coeff j = -toRadius m (radialPart m (P.coeff j)) := by
      rw [coeff_derivative, coeff_derivative, hU]
      have hPj := hP j
      change P.derivative.derivative.coeff j = _ at hPj
      rw [coeff_derivative, coeff_derivative] at hPj
      have ht := congrArg (toRadius m) hPj
      simpa [toRadius, mul_comp, natCast_comp, neg_comp, mul_assoc, mul_left_comm] using ht
    rw [hh, hU, mul_add]
    linear_combination toRadius_radial m hm (P.coeff j)

end
end GarrenBoozer.Vacuum
