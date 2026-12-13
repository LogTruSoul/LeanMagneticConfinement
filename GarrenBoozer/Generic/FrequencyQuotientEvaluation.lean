import GarrenBoozer.Generic.QuotientCoordinates
import Mathlib.Algebra.Polynomial.Inductions

namespace GarrenBoozer.Generic

open Polynomial LaurentPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The class of the frequency variable as a unit of the monic quotient. -/
def frequencyQuotientUnit (p : Polynomial K) (h₀ : p.coeff 0 ≠ 0) : (AdjoinRoot p)ˣ :=
  (quotient_root_isUnit p h₀).unit

@[simp] theorem frequencyQuotientUnit_value (p : Polynomial K) (h₀ : p.coeff 0 ≠ 0) :
    (frequencyQuotientUnit p h₀).val = AdjoinRoot.root p := (quotient_root_isUnit p h₀).unit_spec

/-- The natural quotient evaluation for Laurent polynomials uses only the
constant-coefficient nonvanishing hypothesis of the manuscript. -/
def quotientLaurentEvaluation (p : Polynomial K) (h₀ : p.coeff 0 ≠ 0) :
    LaurentPolynomial K →+* AdjoinRoot p :=
  LaurentPolynomial.eval₂ (AdjoinRoot.of p) (frequencyQuotientUnit p h₀)

@[simp] theorem quotientLaurentEvaluation_polynomial (p q : Polynomial K) (h₀ : p.coeff 0 ≠ 0) :
    quotientLaurentEvaluation p h₀ q.toLaurent = AdjoinRoot.mk p q := by
  rw [quotientLaurentEvaluation, eval₂_toLaurent, frequencyQuotientUnit_value,
    ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]

@[simp] theorem quotientLaurentEvaluation_modulus (p : Polynomial K) (h₀ : p.coeff 0 ≠ 0) :
    quotientLaurentEvaluation p h₀ p.toLaurent = 0 := by simp

/-- The power-coordinate model evaluates Laurent powers using an
explicit inverse of the frequency. -/
def coordinateLaurentEvaluation {n : ℕ} (a : Fin (n+1) → K) (h₀ : a 0 ≠ 0) :
    LaurentPolynomial K →+* FrequencyQuotientCoordinates a :=
  LaurentPolynomial.eval₂ (FrequencyQuotientCoordinates.scalarHom a)
    (FrequencyQuotientCoordinates.frequencyRootUnit a h₀)

@[simp] theorem monicModulus_coeff_zero {n : ℕ} (a : Fin (n+1) → K) :
    (monicModulus a).coeff 0 = a 0 := by
  rw [monicModulus, coeff_add, coeff_X_pow]
  have h : (n+1 : ℕ) ≠ 0 := Nat.succ_ne_zero n
  simp only [Ne.symm h, ite_false, zero_add]
  exact coeff_lowPolynomial a (0 : Fin (n+1))

/-- All Laurent specializations in power coordinates agree with ordinary
quotient evaluation. This is also valid in positive characteristic. -/
theorem coordinateLaurentEvaluation_represents {n : ℕ} (a : Fin (n+1) → K)
    (h₀ : a 0 ≠ 0) (q : LaurentPolynomial K) :
    FrequencyQuotientCoordinates.representHom a (coordinateLaurentEvaluation a h₀ q) =
      quotientLaurentEvaluation (monicModulus a) (by simpa using h₀) q := by
  let H := FrequencyQuotientCoordinates.representHom a
  let d := FrequencyQuotientCoordinates.frequencyRootUnit a h₀
  let u := frequencyQuotientUnit (monicModulus a) (by simpa using h₀)
  have hUnit : Units.map H.toMonoidHom d = u := by
    apply Units.ext
    change FrequencyQuotientCoordinates.represent a (FrequencyQuotientCoordinates.frequencyRoot a) = u.val
    rw [FrequencyQuotientCoordinates.represent_frequencyRoot]
    exact (frequencyQuotientUnit_value _ _).symm
  have hMonomial (i : ℤ) :
      H ((d ^ i).val) = (u ^ i).val := by
    change (Units.map H.toMonoidHom (d ^ i)).val = _
    rw [map_zpow, hUnit]
  change H (LaurentPolynomial.eval₂ (FrequencyQuotientCoordinates.scalarHom a) d q) =
    LaurentPolynomial.eval₂ (AdjoinRoot.of (monicModulus a)) u q
  induction q using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T i c =>
    rw [map_mul, map_mul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, hMonomial]
    have hc : H (FrequencyQuotientCoordinates.scalarHom a c) = AdjoinRoot.of (monicModulus a) c :=
      FrequencyQuotientCoordinates.represent_scalar a c
    rw [hc]

end

end GarrenBoozer.Generic
