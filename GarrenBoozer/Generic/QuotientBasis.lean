import GarrenBoozer.Generic.QuotientNorm
import Mathlib.RingTheory.Norm.Defs

/-! The computed matrix is multiplication by the representative in the monic quotient. -/

namespace GarrenBoozer.Generic

open Polynomial Module

variable {R : Type*} [CommRing R] {n : ℕ}

theorem coeff_lowPolynomial (a : Fin n → R) (i : Fin n) :
    (lowPolynomial a).coeff i.val = a i := by
  classical
  rw [lowPolynomial, finsetSum_coeff]
  simp [Fin.val_inj]

theorem degree_lowPolynomial_lt (a : Fin n → R) : (lowPolynomial a).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [lowPolynomial, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hne : j ≠ i.val := by have ht := i.isLt; omega
  simp [hne]

theorem monicModulus_degree [Nontrivial R] (a : Fin (n+1) → R) :
    (monicModulus a).degree = (n+1 : ℕ) := by
  rw [monicModulus, degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact degree_lowPolynomial_lt a

theorem monicModulus_monic [Nontrivial R] (a : Fin (n+1) → R) : (monicModulus a).Monic := by
  apply (monic_X_pow (n+1)).add_of_left
  rw [degree_X_pow]
  exact degree_lowPolynomial_lt a

theorem monicModulus_natDegree [Nontrivial R] (a : Fin (n+1) → R) :
    (monicModulus a).natDegree = n+1 := natDegree_eq_of_degree_eq_some (monicModulus_degree a)

noncomputable def quotientPowerBasis [Nontrivial R] (a : Fin (n+1) → R) :
    Basis (Fin (n+1)) R (AdjoinRoot (monicModulus a)) :=
  (AdjoinRoot.powerBasisAux' (monicModulus_monic a)).reindex (finCongr (monicModulus_natDegree a))

theorem quotientPowerBasis_apply [Nontrivial R] (a : Fin (n+1) → R) (i : Fin (n+1)) :
    quotientPowerBasis a i = AdjoinRoot.root (monicModulus a)^i.val := by
  rw [quotientPowerBasis, Basis.reindex_apply]
  exact (AdjoinRoot.powerBasis' (monicModulus_monic a)).basis_eq_pow
    ((finCongr (monicModulus_natDegree a)).symm i)

theorem quotientPowerBasis_repr [Nontrivial R] (a q : Fin (n+1) → R) (i : Fin (n+1)) :
    (quotientPowerBasis a).repr (AdjoinRoot.mk (monicModulus a) (lowPolynomial q)) i = q i := by
  rw [quotientPowerBasis, Basis.repr_reindex_apply, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (monicModulus_monic a)).mpr]
  · exact coeff_lowPolynomial q i
  · rw [monicModulus_degree a]
    exact degree_lowPolynomial_lt q

theorem quotientMulMatrix_eq_basis_matrix [Nontrivial R] (a q : Fin (n+1) → R) :
    Algebra.leftMulMatrix (quotientPowerBasis a) (AdjoinRoot.mk (monicModulus a) (lowPolynomial q)) =
      quotientMulMatrix a q := by
  ext i j
  rw [Algebra.leftMulMatrix_apply, Algebra.toMatrix_lmul', quotientPowerBasis_apply, mul_comm,
    ← quotientMulMatrix_represents_multiplication a q j.val, quotientPowerBasis_repr]
  rfl

theorem quotientMulMatrix_det_eq_norm [Nontrivial R] (a q : Fin (n+1) → R) :
    (quotientMulMatrix a q).det = Algebra.norm R (AdjoinRoot.mk (monicModulus a) (lowPolynomial q)) := by
  rw [Algebra.norm_eq_matrix_det (quotientPowerBasis a), quotientMulMatrix_eq_basis_matrix]

theorem quotientMulMatrix_det_ne_zero_of_coprime {K : Type*} [Field K] (a q : Fin (n+1) → K)
    (hc : IsCoprime (monicModulus a) (lowPolynomial q)) : (quotientMulMatrix a q).det ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hc
  have hm := congrArg (AdjoinRoot.mk (monicModulus a)) huv
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at hm
  have hu : IsUnit (AdjoinRoot.mk (monicModulus a) (lowPolynomial q)) :=
    IsUnit.of_mul_eq_one (AdjoinRoot.mk (monicModulus a) v) (by rwa [mul_comm])
  rw [quotientMulMatrix_det_eq_norm]
  exact isUnit_iff_ne_zero.mp (hu.map (Algebra.norm K))

end GarrenBoozer.Generic
