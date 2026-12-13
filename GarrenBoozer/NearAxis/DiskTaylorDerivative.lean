import GarrenBoozer.NearAxis.DiskDerivativeTaylor
import GarrenBoozer.NearAxis.FiniteDerivativeSymmetry
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The Taylor polynomial of a true transverse derivative consumes
one additional input order. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial
open scoped BigOperators Nat

private def coordinateLine (w : Transverse) (i : Fin 2) (t : ℝ) : Transverse :=
  w + t • transverseBasis i

private theorem eval_hasDerivAt_coordinateLine (w : Transverse) (i : Fin 2)
    (p : DiskPolynomial ℝ) :
    HasDerivAt (fun t => eval (coordinateLine w i t) p) (eval w (pderiv i p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa using hasDerivAt_const (0:ℝ) a
  | add p q hp hq =>
    rw [map_add]
    have he : (fun t => eval (coordinateLine w i t) (p+q)) =
        (fun t => eval (coordinateLine w i t) p) + (fun t => eval (coordinateLine w i t) q) := by
      funext t
      simp
    rw [he, map_add]
    exact hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t => coordinateLine w i t j) (transverseBasis i j) 0 := by
      change HasDerivAt ((fun _ : ℝ => w j) + fun t => t * transverseBasis i j) _ _
      simpa only [id_eq, zero_add, one_mul] using
        (hasDerivAt_const (0:ℝ) (w j)).add ((hasDerivAt_id 0).mul_const (transverseBasis i j))
    have he : (fun t => eval (coordinateLine w i t) (p * X j)) =
        (fun t => eval (coordinateLine w i t) p) * (fun t => coordinateLine w i t j) := by
      funext t
      simp
    rw [he]
    convert hp.mul hj using 1
    by_cases hij : i = j
    · subst j
      simp [coordinateLine, Derivation.leibniz, pderiv_X, transverseBasis, smul_eq_mul,
        add_comm, mul_comm]
    · simp [coordinateLine, Derivation.leibniz, pderiv_X, transverseBasis, smul_eq_mul,
        Ne.symm hij, mul_comm]

private theorem eval_pderiv_diagonal (n : ℕ) (A : Transverse [×n]→L[ℝ] ℝ)
    (w : Transverse) (i : Fin 2) :
    eval w (pderiv i (multilinearDiagonalPolynomial n A)) =
      ∑ j, A (Function.update (fun _ => w) j (transverseBasis i)) := by
  let a : Fin n → Transverse := fun _ => w
  let b : Fin n → Transverse := fun _ => transverseBasis i
  have hl : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    change HasDerivAt ((fun _ : ℝ => a) + fun t => t • b) b 0
    simpa only [id_eq, zero_add, one_smul] using
      (hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id 0).smul_const b)
  have h := (A.hasFDerivAt a).comp_hasDerivAt_of_eq 0 hl (by simp)
  have h₁ := (eval_hasDerivAt_coordinateLine w i (multilinearDiagonalPolynomial n A)).deriv
  simp only [eval_multilinearDiagonalPolynomial] at h₁
  have he : (fun t : ℝ => A (fun _ : Fin n => coordinateLine w i t)) =
      (A : (Fin n → Transverse) → ℝ) ∘ (fun t : ℝ => a + t • b) := rfl
  rw [he, h.deriv] at h₁
  simpa [ContinuousMultilinearMap.linearDeriv_apply, a, b] using h₁.symm

private theorem iteratedFDeriv_transversePartial {f : Transverse → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ ((k : WithTop ℕ∞)+1) f 0) (i : Fin 2) (w : Transverse) :
    iteratedFDeriv ℝ k (transversePartial f i) 0 (fun _ => w) =
      iteratedFDeriv ℝ (k+1) f 0 (Fin.snoc (fun _ => w) (transverseBasis i)) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (transverseBasis i)
  have hs : ContDiffAt ℝ (k : WithTop ℕ∞) (fderiv ℝ f) 0 := hf.fderiv_right le_rfl
  have hc := L.iteratedFDeriv_comp_left hs (le_rfl : (k : WithTop ℕ∞) ≤ k)
  rw [iteratedFDeriv_succ_apply_right]
  change iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) 0 (fun _ => w) = _
  rw [hc]
  simp [L]

/-- Taylor coefficients of an actual derivative on a transverse disk.
Only C^(n+1) is needed, including when n is the cubic output order. -/
theorem diskTaylor_transversePartial {f : Transverse → ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ ((n : WithTop ℕ∞)+1) f 0) (i : Fin 2) :
    diskTaylor (transversePartial f i) n = pderiv i (diskTaylor f (n+1)) := by
  apply MvPolynomial.funext
  intro w
  let term (g : Transverse → ℝ) (k : ℕ) :=
    C (R := ℝ) ((k ! : ℝ)⁻¹) * multilinearDiagonalPolynomial k (iteratedFDeriv ℝ k g 0)
  change eval w (∑ k ∈ Finset.range (n+1), term (transversePartial f i) k) =
    eval w (pderiv i (∑ k ∈ Finset.range (n+1+1), term f k))
  have hconst : pderiv i (term f 0) = 0 := by
    simp [term, multilinearDiagonalPolynomial]
  rw [Finset.sum_range_succ' (term f) (n+1)]
  simp only [map_add, hconst, add_zero, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkr : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hkn
  have hkf : ContDiffAt ℝ ((k : WithTop ℕ∞)+1) f 0 := hf.of_le (by gcongr)
  simp only [term, pderiv_C_mul, map_mul, eval_C,
    eval_multilinearDiagonalPolynomial, eval_pderiv_diagonal]
  simp_rw [finiteDerivative_update_eq_last hkf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← iteratedFDeriv_transversePartial hkf i w]
  have hfactor : (((k+1) ! : ℝ)⁻¹) * (↑(k+1) : ℝ) = ((k ! : ℝ)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
    have hpos : (↑(k+1) : ℝ) ≠ 0 := by positivity
    rw [mul_assoc, inv_mul_cancel₀ hpos, mul_one]
  rw [← mul_assoc, hfactor]

end GarrenBoozer.NearAxis
