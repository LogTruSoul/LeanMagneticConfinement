import GarrenBoozer.Generic.FrequencyQuotientEvaluation
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

namespace GarrenBoozer.Generic

open Polynomial FrequencyQuotientCoordinates

variable {K : Type*} [Field K] {n : ℕ}

theorem coordinateLaurentEvaluation_lowPolynomial (a v : Fin (n+1) → K) (h₀ : a 0 ≠ 0) :
    coordinateLaurentEvaluation a h₀ (lowPolynomial v).toLaurent = ⟨v⟩ := by
  apply FrequencyQuotientCoordinates.ext
  apply quotientCoordinates_injective a
  change representHom a (coordinateLaurentEvaluation a h₀ (lowPolynomial v).toLaurent) = _
  rw [coordinateLaurentEvaluation_represents,quotientLaurentEvaluation_polynomial]

theorem monic_eq_prod_of_distinct_roots {p : K[X]} (hm : p.Monic)
    (roots : Finset K) (hdeg : p.natDegree ≤ roots.card)
    (hr : ∀ d ∈ roots, p.eval d = 0) : p = ∏ d ∈ roots, (X-C d) := by
  have hmon := monic_prod_X_sub_C (fun d : K => d) roots
  apply eq_of_monic_of_dvd_of_natDegree_le hmon hm
  · exact Finset.prod_dvd_of_coprime
      (fun d _ e _ hde => isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hde)))
      (fun d hd => dvd_iff_isRoot.2 (hr d hd))
  · rw [natDegree_prod_of_monic _ _ (fun d _ => monic_X_sub_C d)]
    simpa [natDegree_X_sub_C] using hdeg

/-- At a split simple modulus with nonzero roots, it suffices to
evaluate the original Laurent representatives at the scalar roots. -/
theorem coordinateLaurentEvaluation_eq_of_split_roots (a : Fin (n+1) → K) (h₀ : a 0 ≠ 0)
    (roots : Finset K) (hr : ∀ d ∈ roots, d ≠ 0)
    (hp : monicModulus a = ∏ d ∈ roots, (X-C d)) (f g : LaurentPolynomial K)
    (he : ∀ d (hd : d ∈ roots),
      LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d (hr d hd)) f =
        LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d (hr d hd)) g) :
    coordinateLaurentEvaluation a h₀ f = coordinateLaurentEvaluation a h₀ g := by
  let p := monicModulus a
  have hpc : p.coeff 0 ≠ 0 := by simpa only [p,monicModulus_coeff_zero] using h₀
  let E := quotientLaurentEvaluation p hpc
  obtain ⟨k,q,hq⟩ := (f-g).exists_T_pow
  have hDiv : p ∣ q := by
    change monicModulus a ∣ q
    rw [hp]
    apply Finset.prod_dvd_of_coprime
    · intro d _ e _ hde
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hde))
    · intro d hd
      apply dvd_iff_isRoot.2
      have hv := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d (hr d hd))) hq
      simpa only [IsRoot,LaurentPolynomial.eval₂_toLaurent,eval₂_id,map_mul,map_sub,he d hd,
        sub_self,zero_mul,Units.val_mk0] using hv
  have hz : E q.toLaurent = 0 := by
    exact (quotientLaurentEvaluation_polynomial p q hpc).trans (AdjoinRoot.mk_eq_zero.2 hDiv)
  rw [hq,map_mul] at hz
  have hunit : IsUnit (E (LaurentPolynomial.T (R := K) (k : ℤ))) :=
    (LaurentPolynomial.isUnit_T _).map E
  have hzero := hunit.mul_right_cancel (hz.trans (zero_mul _).symm)
  apply FrequencyQuotientCoordinates.ext
  apply quotientCoordinates_injective a
  change representHom a (coordinateLaurentEvaluation a h₀ f) =
    representHom a (coordinateLaurentEvaluation a h₀ g)
  simp only [coordinateLaurentEvaluation_represents]
  change E f = E g
  rwa [map_sub,sub_eq_zero] at hzero

theorem coordinateLaurentEvaluation_eq_of_coprime_factors {n₁ n₂ : ℕ}
    (a : Fin (n+1) → K) (a₁ : Fin (n₁+1) → K) (a₂ : Fin (n₂+1) → K)
    (h₀ : a 0 ≠ 0) (h₁ : a₁ 0 ≠ 0) (h₂ : a₂ 0 ≠ 0)
    (ha : monicModulus a = monicModulus a₁*monicModulus a₂)
    (hcop : IsCoprime (monicModulus a₁) (monicModulus a₂)) (f g : LaurentPolynomial K)
    (he₁ : coordinateLaurentEvaluation a₁ h₁ f = coordinateLaurentEvaluation a₁ h₁ g)
    (he₂ : coordinateLaurentEvaluation a₂ h₂ f = coordinateLaurentEvaluation a₂ h₂ g) :
    coordinateLaurentEvaluation a h₀ f = coordinateLaurentEvaluation a h₀ g := by
  obtain ⟨m,P,hP⟩ := (f-g).exists_T_pow
  have hDiv {p : K[X]} (hp : p.coeff 0 ≠ 0)
      (h : quotientLaurentEvaluation p hp f = quotientLaurentEvaluation p hp g) : p ∣ P := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [← quotientLaurentEvaluation_polynomial p P hp,hP,map_mul,map_sub,h,sub_self,zero_mul]
  have hExact₁ : quotientLaurentEvaluation (monicModulus a₁) (by simpa using h₁) f =
      quotientLaurentEvaluation (monicModulus a₁) (by simpa using h₁) g := by
    simpa only [coordinateLaurentEvaluation_represents] using congrArg (representHom a₁) he₁
  have hExact₂ : quotientLaurentEvaluation (monicModulus a₂) (by simpa using h₂) f =
      quotientLaurentEvaluation (monicModulus a₂) (by simpa using h₂) g := by
    simpa only [coordinateLaurentEvaluation_represents] using congrArg (representHom a₂) he₂
  have hPdiv : monicModulus a ∣ P := by
    rw [ha]
    exact hcop.mul_dvd (hDiv _ hExact₁) (hDiv _ hExact₂)
  let E := quotientLaurentEvaluation (monicModulus a) (by simpa using h₀)
  have hz : E P.toLaurent = 0 :=
    (quotientLaurentEvaluation_polynomial _ _ _).trans (AdjoinRoot.mk_eq_zero.2 hPdiv)
  rw [hP,map_mul] at hz
  have hzero := ((LaurentPolynomial.isUnit_T (R := K) (m : ℤ)).map E).mul_right_cancel
    (hz.trans (zero_mul _).symm)
  apply FrequencyQuotientCoordinates.ext
  apply quotientCoordinates_injective a
  change representHom a (coordinateLaurentEvaluation a h₀ f) =
    representHom a (coordinateLaurentEvaluation a h₀ g)
  simp only [coordinateLaurentEvaluation_represents]
  change E f = E g
  rwa [map_sub,sub_eq_zero] at hzero

end GarrenBoozer.Generic
