import GarrenBoozer.NearAxis.TriangularEvaluator
import GarrenBoozer.NearAxis.TransverseCoefficientArithmetic

namespace GarrenBoozer.NearAxis

open MvPolynomial Finsupp

noncomputable section

variable {K : Type*} [CommRing K]

/-- The coefficient of a surviving monomial in the binormal primitive
can be checked without enumerating the support of its integrand. -/
theorem primitiveVWith_coeff_add_single (invSucc : ℕ → K)
    (p : DiskPolynomial K) (d : Fin 2 →₀ ℕ) :
    (primitiveVWith invSucc p).coeff (d+single 1 1) = p.coeff d*invSucc (d 1) := by
  simp only [primitiveVWith,coeff_sum]
  rw [Finset.sum_eq_single d]
  · simp [coeff_monomial]
  · intro e _ he
    have hne : e+single 1 1 ≠ d+single 1 1 := fun h => he (add_right_cancel h)
    simp [coeff_monomial,hne]
  · intro hd
    have hz : p.coeff d = 0 := by
      by_contra hh
      exact hd (MvPolynomial.mem_support_iff.mpr hh)
    simp [hz]

theorem transverseCoefficient_primitiveVWith_succ
    (invSucc : ℕ → K) (p : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (primitiveVWith invSucc p) i (j+1) =
      transverseCoefficient p i j * invSucc j := by
  have h : single 0 i+(single 1 j : Fin 2 →₀ ℕ)+single 1 1 = single 0 i+single 1 (j+1) := by
    rw [add_assoc,← single_add]
  unfold transverseCoefficient
  rw [← h,primitiveVWith_coeff_add_single]
  simp

theorem transverseCoefficient_primitiveVWith_zero
    (invSucc : ℕ → K) (p : DiskPolynomial K) (i : ℕ) :
    transverseCoefficient (primitiveVWith invSucc p) i 0 = 0 := by
  simpa [transverseCoefficient] using primitiveVWith_coeff_pure_u invSucc p i

theorem transverseCoefficient_homogeneousComponent
    (p : DiskPolynomial K) (n i j : ℕ) :
    transverseCoefficient (homogeneousComponent n p) i j =
      if i+j = n then transverseCoefficient p i j else 0 := by
  simp [transverseCoefficient,coeff_homogeneousComponent,map_add,degree_single]

/-- Compare monomials using only their two natural-number exponents. -/
theorem transverseCoefficient_monomial (c : K) (r s i j : ℕ) :
    transverseCoefficient (monomial (single 0 r+single 1 s) c) i j =
      if i = r ∧ j = s then c else 0 := by
  have h : single 0 r+(single 1 s : Fin 2 →₀ ℕ) = single 0 i+single 1 j ↔ i = r ∧ j = s := by
    constructor
    · intro h
      exact ⟨(by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h.symm),
        (by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h.symm)⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [transverseCoefficient,coeff_monomial,h]

theorem transverseCoefficient_C (c : K) (i j : ℕ) :
    transverseCoefficient (C c) i j = if i = 0 ∧ j = 0 then c else 0 := by
  simpa only [single_zero,add_zero,monomial_zero'] using transverseCoefficient_monomial c 0 0 i j

theorem transverseCoefficient_u (i j : ℕ) :
    transverseCoefficient (uPoly : DiskPolynomial K) i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  rw [show (uPoly : DiskPolynomial K) = monomial (single 0 1) 1 from rfl]
  simpa only [single_zero,add_zero] using transverseCoefficient_monomial (1 : K) 1 0 i j

theorem transverseCoefficient_v (i j : ℕ) :
    transverseCoefficient (vPoly : DiskPolynomial K) i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [show (vPoly : DiskPolynomial K) = monomial (single 1 1) 1 from rfl]
  simpa only [single_zero,zero_add] using transverseCoefficient_monomial (1 : K) 0 1 i j

end

end GarrenBoozer.NearAxis
