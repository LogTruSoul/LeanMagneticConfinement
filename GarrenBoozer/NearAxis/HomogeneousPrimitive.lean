import GarrenBoozer.NearAxis.JetOrder

/-! The `v` primitive in the triangular recurrence, with its free coefficient
and the particular solution whose `u^n` coefficient is zero. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Finsupp
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- Integrate each monomial with respect to `v`, choosing zero coefficient for
every monomial independent of `v`. -/
noncomputable def primitiveV (p : DiskPolynomial K) : DiskPolynomial K :=
  ∑ d ∈ p.support, monomial (d + single 1 1) (p.coeff d / ((d 1 : K) + 1))

private theorem pderiv_primitive_monomial (d : Fin 2 →₀ ℕ) (a : K) :
    pderiv 1 (monomial (d + single 1 1) (a / ((d 1 : K) + 1)) : DiskPolynomial K) = monomial d a := by
  have hd : (d 1 : K) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (d 1)
  rw [pderiv_monomial, add_tsub_cancel_right]
  simp [Finsupp.add_apply, Nat.cast_add, hd]

theorem pderiv_primitiveV (p : DiskPolynomial K) : pderiv 1 (primitiveV p) = p := by
  simp only [primitiveV, map_sum, pderiv_primitive_monomial]
  exact p.as_sum.symm

omit [CharZero K] in
theorem primitiveV_homogeneous {p : DiskPolynomial K} {n : ℕ} (h : p.IsHomogeneous n) :
    (primitiveV p).IsHomogeneous (n + 1) := by
  apply IsHomogeneous.sum
  intro d hd
  apply isHomogeneous_monomial
  have hdeg : d.degree = n := by
    rw [degree_eq_weight_one]
    exact h (MvPolynomial.mem_support_iff.mp hd)
  simp [map_add, hdeg]

omit [CharZero K] in
theorem primitiveV_coeff_pure_u (p : DiskPolynomial K) (n : ℕ) :
    (primitiveV p).coeff (single 0 n) = 0 := by
  simp only [primitiveV, coeff_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hd : (d + single 1 1 : Fin 2 →₀ ℕ) ≠ single 0 n := by
    intro heq
    have h₁ := congrFun (congrArg DFunLike.coe heq) (1 : Fin 2)
    simp [Finsupp.add_apply] at h₁
  simp [coeff_monomial, hd]

theorem coeff_eq_zero_of_pderivV_eq_zero_of_units {R : Type*} [CommRing R]
    (hu : ∀ n : ℕ, IsUnit ((n : R) + 1)) {p : DiskPolynomial R} (h : pderiv 1 p = 0)
    (d : Fin 2 →₀ ℕ) (hd : 0 < d 1) : p.coeff d = 0 := by
  have hle : single (1 : Fin 2) (1 : ℕ) ≤ d := by
    intro i
    by_cases hi : i = 1
    · simp [hi]
      omega
    · simp [Ne.symm hi]
  let a := d - single 1 1
  have ha : a + single 1 1 = d := tsub_add_cancel_of_le hle
  have hm := congrArg (fun q : DiskPolynomial R ↦ q.coeff a) h
  simp only [coeff_pderiv, ha] at hm
  exact (hu (a 1)).mul_right_cancel (hm.trans (zero_mul _).symm)

theorem coeff_eq_zero_of_pderivV_eq_zero {p : DiskPolynomial K} (h : pderiv 1 p = 0)
    (d : Fin 2 →₀ ℕ) (hd : 0 < d 1) : p.coeff d = 0 :=
  coeff_eq_zero_of_pderivV_eq_zero_of_units
    (fun n => isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)) h d hd

theorem homogeneous_kernel_pderivV_of_units {R : Type*} [CommRing R]
    (hu : ∀ k : ℕ, IsUnit ((k : R) + 1)) {p : DiskPolynomial R} {n : ℕ}
    (h : p.IsHomogeneous n) (hk : pderiv 1 p = 0) :
    p = monomial (single 0 n) (p.coeff (single 0 n)) := by
  ext d
  by_cases hd : d = single 0 n
  · subst d
    simp [coeff_monomial]
  · have hnz : p.coeff d = 0 := by
      by_contra hc
      have hdeg : d.degree = n := by rw [degree_eq_weight_one]; exact h hc
      have hv : d 1 = 0 := by
        by_contra hd₁
        exact hc (coeff_eq_zero_of_pderivV_eq_zero_of_units hu hk d (Nat.pos_of_ne_zero hd₁))
      have hu : d 0 = n := by
        simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two, hv] using hdeg
      apply hd
      ext i
      fin_cases i
      · simpa using hu
      · simpa using hv
    simp [coeff_monomial, hnz, Ne.symm hd]

theorem homogeneous_kernel_pderivV {p : DiskPolynomial K} {n : ℕ}
    (h : p.IsHomogeneous n) (hk : pderiv 1 p = 0) :
    p = monomial (single 0 n) (p.coeff (single 0 n)) :=
  homogeneous_kernel_pderivV_of_units
    (fun k => isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero k)) h hk

theorem primitiveV_with_free_coefficient {Y p : DiskPolynomial K} {n : ℕ}
    (hY : Y.IsHomogeneous (n + 1)) (hp : p.IsHomogeneous n) (h : pderiv 1 Y = p) :
    Y = primitiveV p + monomial (single 0 (n + 1)) (Y.coeff (single 0 (n + 1))) := by
  have hprod := homogeneous_kernel_pderivV (hY.sub (primitiveV_homogeneous hp)) (p := Y - primitiveV p)
    (by rw [map_sub, h, pderiv_primitiveV, sub_self])
  have hc : (Y - primitiveV p).coeff (single 0 (n + 1)) = Y.coeff (single 0 (n + 1)) := by
    rw [coeff_sub, primitiveV_coeff_pure_u, sub_zero]
  rw [hc] at hprod
  rw [sub_eq_iff_eq_add] at hprod
  simpa [add_comm] using hprod

end GarrenBoozer.NearAxis
