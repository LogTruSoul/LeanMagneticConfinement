import GarrenBoozer.NearAxis.TransverseJet
import Mathlib.Algebra.Polynomial.Derivative

/-! Polynomial restriction to transverse rays. Restricting before coefficient
extraction avoids expanding multivariate terms irrelevant to a given row. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

variable {K : Type*} [CommRing K]

/-- Restrict a transverse polynomial to the line through w at the origin,
retaining its radial parameter as a formal variable. -/
noncomputable def diskRayHom (w : Fin 2 → K) : DiskPolynomial K →+* Polynomial K :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (w i) * Polynomial.X)

theorem diskRayHom_coefficient (w : Fin 2 → K) (p : DiskPolynomial K) (n : ℕ) :
    (diskRayHom w p).coeff n = eval w (homogeneousComponent n p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    have he : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
      ext j
      fin_cases j <;> simp [Finsupp.add_apply]
    have hdeg : e.degree = e 0 + e 1 := by
      conv_lhs => rw [he]
      simp
    have hm : (monomial e a : DiskPolynomial K) = C a * (X 0)^(e 0) * (X 1)^(e 1) := by
      rw [C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
      exact congrArg (fun d => monomial d a) he
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a rfl), hdeg]
    rw [hm]
    simp only [diskRayHom, map_mul, map_pow, eval₂Hom_X', eval₂Hom_C]
    have hv : Polynomial.C a * (Polynomial.C (w 0) * Polynomial.X)^(e 0) *
        (Polynomial.C (w 1) * Polynomial.X)^(e 1) =
          Polynomial.C (a*(w 0)^(e 0)*(w 1)^(e 1))*Polynomial.X^(e 0+e 1) := by
      simp only [map_mul, map_pow, mul_pow, pow_add]
      ring
    rw [hv, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hn : n = e 0 + e 1
    · simp [hn, map_mul, map_pow]
    · simp [hn]
  | add p q hp hq =>
    simp [map_add, hp, hq]

end GarrenBoozer.NearAxis
