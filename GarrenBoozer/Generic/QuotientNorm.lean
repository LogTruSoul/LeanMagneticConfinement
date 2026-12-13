import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-! The power-basis determinant used in the three frequency charts. -/

namespace GarrenBoozer.Generic

open Polynomial
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A polynomial specified by its coefficients in ascending order. -/
noncomputable def lowPolynomial (v : Fin n → R) : R[X] :=
  ∑ i, C (v i) * X ^ i.val

/-- Multiply a representative by `X` and replace `X^(n+1)` by the negative tail. -/
def shiftReduce (a v : Fin (n + 1) → R) : Fin (n + 1) → R :=
  fun i => Fin.cons (α := fun _ => R) 0 (fun j : Fin n => v j.castSucc) i - v (Fin.last n) * a i

noncomputable def monicModulus (a : Fin (n + 1) → R) : R[X] := X ^ (n + 1) + lowPolynomial a

/-- Columns are the successive reduced multiples of the representative `q`. -/
def quotientMulMatrix (a q : Fin (n + 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j => ((shiftReduce a)^[j.val] q) i

theorem det_quotientMulMatrix_eq_bird (a q : Fin (n + 1) → R) :
    (quotientMulMatrix a q).det = BirdDet.birdDet (n + 1) (quotientMulMatrix a q).toArray := by
  rw [← Matrix.ofArray_toArray (quotientMulMatrix a q), BirdDet.det_eq_birdDet]
  rw [Matrix.ofArray_toArray]

theorem lowPolynomial_shiftReduce (a v : Fin (n + 1) → R) :
    lowPolynomial (shiftReduce a v) =
      X * lowPolynomial v - C (v (Fin.last n)) * monicModulus a := by
  unfold lowPolynomial shiftReduce monicModulus
  simp_rw [map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun i => C (v i) * X ^ i.val)]
  simp only [Fin.cons_zero, map_zero, zero_mul, zero_add, Fin.cons_succ,
    Fin.val_succ, Fin.val_castSucc, Fin.val_last, pow_succ, mul_add]
  rw [lowPolynomial, Finset.mul_sum, Finset.mul_sum]
  simp_rw [mul_left_comm X, ← mul_assoc _ _ X]
  have h : (∑ i : Fin n, C (v i.castSucc) * X ^ i.val * X) =
      ∑ i : Fin n, C (v i.castSucc) * (X * X ^ i.val) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  ring

theorem quotientMulMatrix_represents_multiplication (a q : Fin (n + 1) → R) (j : ℕ) :
    let p := monicModulus a
    AdjoinRoot.mk p (lowPolynomial ((shiftReduce a)^[j] q)) =
      AdjoinRoot.root p ^ j * AdjoinRoot.mk p (lowPolynomial q) := by
  dsimp only
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', lowPolynomial_shiftReduce, map_sub, map_mul,
      AdjoinRoot.mk_X, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero, ih, pow_succ]
    ring

theorem quotient_root_isUnit {K : Type*} [Field K] (p : K[X]) (h0 : p.coeff 0 ≠ 0) :
    IsUnit (AdjoinRoot.root p) := by
  obtain ⟨g, hg⟩ := p.X_dvd_sub_C
  have hg' := congrArg (AdjoinRoot.mk p) hg
  rw [map_sub, AdjoinRoot.mk_self, zero_sub, map_mul, AdjoinRoot.mk_X] at hg'
  refine IsUnit.of_mul_eq_one (AdjoinRoot.mk p g * AdjoinRoot.mk p (C (-(p.coeff 0)⁻¹))) ?_
  have hC : -(C (p.coeff 0)) = C (-(p.coeff 0)) := (map_neg C _).symm
  rw [← mul_assoc, ← hg', ← map_neg, ← map_mul, hC, ← C.map_mul,
    neg_mul_neg, mul_inv_cancel₀ h0, C.map_one, map_one]

theorem quotientMulMatrix_map {S : Type*} [CommRing S] (f : R →+* S)
    (a q : Fin (n + 1) → R) :
    (quotientMulMatrix a q).map f = quotientMulMatrix (f ∘ a) (f ∘ q) := by
  have hs (v : Fin (n + 1) → R) : f ∘ shiftReduce a v = shiftReduce (f ∘ a) (f ∘ v) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [shiftReduce]
    · simp [shiftReduce]
  have hi (j : ℕ) : f ∘ ((shiftReduce a)^[j] q) = ((shiftReduce (f ∘ a))^[j] (f ∘ q)) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hs, ih]
  ext i j
  exact congrFun (hi j.val) i

theorem quotient_norm_good_reduction {S : Type*} [CommRing S] (reduction : R →+* S)
    (a q : Fin (n + 1) → R) (h : (quotientMulMatrix (reduction ∘ a) (reduction ∘ q)).det ≠ 0) :
    (quotientMulMatrix a q).det ≠ 0 := by
  intro hz
  apply h
  rw [← quotientMulMatrix_map reduction a q]
  change (reduction.mapMatrix (quotientMulMatrix a q)).det = 0
  rw [← reduction.map_det, hz, map_zero]

theorem eval_quotientMulMatrix_column (a q : Fin (n + 1) → R) {x : R}
    (hx : (monicModulus a).eval x = 0) (j : ℕ) :
    (lowPolynomial ((shiftReduce a)^[j] q)).eval x = x ^ j * (lowPolynomial q).eval x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', lowPolynomial_shiftReduce, eval_sub, eval_mul, eval_X,
      eval_mul, hx, mul_zero, sub_zero, ih, pow_succ]
    ring

theorem quotientMulMatrix_no_common_root {K : Type*} [Field K] {n : ℕ}
    (a q : Fin (n + 1) → K) (hd : (quotientMulMatrix a q).det ≠ 0) {x : K}
    (hx : (monicModulus a).eval x = 0) : (lowPolynomial q).eval x ≠ 0 := by
  intro hq
  let M := quotientMulMatrix a q
  let powers : Fin (n + 1) → K := fun i => x ^ i.val
  have hz : powers ᵥ* M = 0 := by
    ext j
    have h := eval_quotientMulMatrix_column a q hx j.val
    rw [hq, mul_zero] at h
    simp only [lowPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at h
    simp only [powers, M, Matrix.vecMul, dotProduct, quotientMulMatrix, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hi : IsUnit M.det := isUnit_iff_ne_zero.mpr hd
  have hp : powers = 0 := calc
    powers = powers ᵥ* (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv _ hi, Matrix.vecMul_one]
    _ = 0 := by rw [← Matrix.vecMul_vecMul, hz, Matrix.zero_vecMul]
  have hn : (1 : K) = 0 := by
    simpa [powers] using congrFun hp (0 : Fin (n + 1))
  exact one_ne_zero hn

end GarrenBoozer.Generic
