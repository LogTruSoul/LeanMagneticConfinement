import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The quartic analogue of Mathlib's `discr_of_degree_eq_three`.
The proof evaluates Mathlib's normalized derivative Sylvester matrix. -/

namespace Polynomial

open Set
open scoped Matrix

variable {R : Type*} [CommRing R]

private theorem sylvesterDeriv_of_natDegree_eq_four {f : R[X]} (hf : f.natDegree = 4) :
    f.sylvesterDeriv.reindex (finCongr <| by rw [hf]) (finCongr <| by rw [hf]) =
    !![f.coeff 0, 0, 0, f.coeff 1, 0, 0, 0;
       f.coeff 1, f.coeff 0, 0, 2 * f.coeff 2, f.coeff 1, 0, 0;
       f.coeff 2, f.coeff 1, f.coeff 0, 3 * f.coeff 3, 2 * f.coeff 2, f.coeff 1, 0;
       f.coeff 3, f.coeff 2, f.coeff 1, 4 * f.coeff 4, 3 * f.coeff 3, 2 * f.coeff 2, f.coeff 1;
       f.coeff 4, f.coeff 3, f.coeff 2, 0, 4 * f.coeff 4, 3 * f.coeff 3, 2 * f.coeff 2;
       0, f.coeff 4, f.coeff 3, 0, 0, 4 * f.coeff 4, 3 * f.coeff 3;
       0, 0, 1, 0, 0, 0, 4] := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [sylvesterDeriv, hf, OfNat.ofNat_ne_zero, ↓reduceDIte, sylvester, Fin.addCases,
    Nat.add_one_sub_one, Fin.val_castLT, mem_Icc, Fin.val_fin_le, Fin.val_subNat, Fin.val_cast,
    tsub_le_iff_right, coeff_derivative, eq_rec_constant, dite_eq_ite, Nat.reduceMul, Nat.reduceSub,
    Nat.cast_ofNat, Matrix.reindex_apply, finCongr_symm, Matrix.submatrix_apply, finCongr_apply,
    Fin.cast_mk, Matrix.updateRow_apply, Fin.mk.injEq, Matrix.of_apply, Fin.mk_le_mk,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  have hi' : i ∈ Finset.range 7 := Finset.mem_range.mpr hi
  have hj' : j ∈ Finset.range 7 := Finset.mem_range.mpr hj
  fin_cases hi' <;>
    fin_cases hj' <;> norm_num [mul_comm, Matrix.cons_val]

set_option maxHeartbeats 1800000 in
/-- The discriminant of a degree-four polynomial, expressed in its coefficients. -/
theorem discr_of_natDegree_eq_four {f : R[X]} (hf : f.natDegree = 4) :
    let a := f.coeff 4
    let b := f.coeff 3
    let c := f.coeff 2
    let d := f.coeff 1
    let e := f.coeff 0
    f.discr = 256*a^3*e^3 - 192*a^2*b*d*e^2 - 128*a^2*c^2*e^2 + 144*a^2*c*d^2*e -
      27*a^2*d^4 + 144*a*b^2*c*e^2 - 6*a*b^2*d^2*e - 80*a*b*c^2*d*e +
      18*a*b*c*d^3 + 16*a*c^4*e - 4*a*c^3*d^2 - 27*b^4*e^2 + 18*b^3*c*d*e -
      4*b^3*d^3 - 4*b^2*c^3*e + b^2*c^2*d^2 := by
  dsimp only
  let e : Fin ((f.natDegree - 1) + f.natDegree) ≃ Fin 7 := finCongr (by rw [hf])
  rw [discr, ← Matrix.det_reindex_self e, sylvesterDeriv_of_natDegree_eq_four hf]
  simp [Matrix.det_succ_row_zero (n := 6), Matrix.det_succ_row_zero (n := 5),
    Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3), Fin.succAbove,
    Matrix.det_fin_three, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, hf]
  ring

end Polynomial
