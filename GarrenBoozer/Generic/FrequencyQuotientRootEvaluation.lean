import GarrenBoozer.Generic.QuotientCoordinates

namespace GarrenBoozer.Generic.FrequencyQuotientCoordinates

open Polynomial

variable {K R : Type*} [CommRing K] [Nontrivial K] [CommRing R] {n : ℕ}

/-- Evaluate the power coordinates at a specified root in any target ring. -/
noncomputable def evaluateAtRoot (a : Fin (n+1) → K) (f : K →+* R)
    (z : R) (hz : (monicModulus a).eval₂ f z = 0) : FrequencyQuotientCoordinates a →+* R :=
  (AdjoinRoot.lift f z hz).comp (representHom a)

@[simp] theorem evaluateAtRoot_scalar (a : Fin (n+1) → K) (f : K →+* R)
    (z : R) (hz : (monicModulus a).eval₂ f z = 0) (c : K) :
    evaluateAtRoot a f z hz (scalarHom a c) = f c := by
  change AdjoinRoot.lift f z hz (represent a (scalar a c)) = f c
  rw [represent_scalar,AdjoinRoot.lift_of]

@[simp] theorem evaluateAtRoot_frequencyRoot (a : Fin (n+1) → K) (f : K →+* R)
    (z : R) (hz : (monicModulus a).eval₂ f z = 0) :
    evaluateAtRoot a f z hz (frequencyRoot a) = z := by
  change AdjoinRoot.lift f z hz (represent a (frequencyRoot a)) = z
  rw [represent_frequencyRoot,AdjoinRoot.lift_root]

theorem evaluateAtRoot_coordinates (a v : Fin (n+1) → K) (f : K →+* R)
    (z : R) (hz : (monicModulus a).eval₂ f z = 0) :
    evaluateAtRoot a f z hz ⟨v⟩ = (lowPolynomial v).eval₂ f z := by
  change AdjoinRoot.lift f z hz (AdjoinRoot.mk (monicModulus a) (lowPolynomial v)) = _
  rw [AdjoinRoot.lift_mk]

end GarrenBoozer.Generic.FrequencyQuotientCoordinates
