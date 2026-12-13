import GarrenBoozer.Generic.QuotientBasis

namespace GarrenBoozer.Generic

open Polynomial
open scoped BigOperators

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Product in the power coordinates of the monic quotient. Each column
of the multiplication matrix is formed by the checked frequency shift. -/
def quotientCoordinateProduct (a v w : Fin (n+1) → K) : Fin (n+1) → K :=
  fun i => ∑ j : Fin (n+1), w j * quotientMulMatrix a v i j

private theorem lowPolynomial_add_commRing (v w : Fin (n+1) → K) :
    lowPolynomial (v+w) = lowPolynomial v+lowPolynomial w := by
  simp only [lowPolynomial, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private theorem lowPolynomial_smul_commRing (c : K) (v : Fin (n+1) → K) :
    lowPolynomial (c • v) = C c * lowPolynomial v := by
  simp only [lowPolynomial, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

private theorem lowPolynomial_sum_commRing {ι : Type*} (s : Finset ι) (f : ι → Fin (n+1) → K) :
    lowPolynomial (∑ j ∈ s, f j) = ∑ j ∈ s, lowPolynomial (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lowPolynomial]
  | insert j s hjs ih => simp only [Finset.sum_insert hjs, lowPolynomial_add_commRing, ih]

theorem quotientCoordinateProduct_represents (a v w : Fin (n+1) → K) :
    let p := monicModulus a
    AdjoinRoot.mk p (lowPolynomial (quotientCoordinateProduct a v w)) =
      AdjoinRoot.mk p (lowPolynomial v) * AdjoinRoot.mk p (lowPolynomial w) := by
  intro p
  have he : quotientCoordinateProduct a v w =
      ∑ j : Fin (n+1), (w j) • ((shiftReduce a)^[j.val] v) := by
    funext i
    simp [quotientCoordinateProduct, quotientMulMatrix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he, lowPolynomial_sum_commRing, map_sum]
  have ht (i : Fin (n+1)) :
      AdjoinRoot.mk p (lowPolynomial ((shiftReduce a)^[i.val] v)) =
        AdjoinRoot.root p ^ i.val * AdjoinRoot.mk p (lowPolynomial v) :=
    quotientMulMatrix_represents_multiplication a v i.val
  simp_rw [lowPolynomial_smul_commRing, map_mul, AdjoinRoot.mk_C, ht]
  have hw : AdjoinRoot.mk p (lowPolynomial w) =
      ∑ j : Fin (n+1), AdjoinRoot.of p (w j) * AdjoinRoot.root p^j.val := by
    unfold lowPolynomial
    simp only [map_sum, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X]
  rw [hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Equality of quotient power coordinates can be checked componentwise,
without deciding equality of arbitrary quotient representatives. -/
theorem quotientCoordinates_injective [Nontrivial K] (a : Fin (n+1) → K) :
    Function.Injective (fun v : Fin (n+1) → K => AdjoinRoot.mk (monicModulus a) (lowPolynomial v)) := by
  intro v w h
  funext i
  have hi := congrArg (fun z => (quotientPowerBasis a).repr z i) h
  rwa [quotientPowerBasis_repr, quotientPowerBasis_repr] at hi

/-- Power-coordinate representatives with finite, explicit arithmetic.
The parameter is the nonleading part of the monic modulus. -/
@[ext] structure FrequencyQuotientCoordinates (a : Fin (n+1) → K) where
  coeff : Fin (n+1) → K
  deriving DecidableEq

namespace FrequencyQuotientCoordinates

variable (a : Fin (n+1) → K)

def scalar (c : K) : FrequencyQuotientCoordinates a := ⟨Fin.cons c 0⟩

instance : Zero (FrequencyQuotientCoordinates a) := ⟨⟨0⟩⟩
instance : One (FrequencyQuotientCoordinates a) := ⟨scalar a 1⟩
instance : Add (FrequencyQuotientCoordinates a) := ⟨fun v w => ⟨v.coeff+w.coeff⟩⟩
instance : Neg (FrequencyQuotientCoordinates a) := ⟨fun v => ⟨-v.coeff⟩⟩
instance : Sub (FrequencyQuotientCoordinates a) := ⟨fun v w => ⟨v.coeff-w.coeff⟩⟩
instance : Mul (FrequencyQuotientCoordinates a) := ⟨fun v w => ⟨quotientCoordinateProduct a v.coeff w.coeff⟩⟩
instance : SMul ℕ (FrequencyQuotientCoordinates a) := ⟨fun j v => ⟨(j : K) • v.coeff⟩⟩
instance : SMul ℤ (FrequencyQuotientCoordinates a) := ⟨fun j v => ⟨(j : K) • v.coeff⟩⟩
instance : NatCast (FrequencyQuotientCoordinates a) := ⟨fun j => scalar a j⟩
instance : IntCast (FrequencyQuotientCoordinates a) := ⟨fun j => scalar a j⟩

private def coordinatePow (v : FrequencyQuotientCoordinates a) : ℕ → FrequencyQuotientCoordinates a
  | 0 => 1
  | j+1 => coordinatePow v j * v

instance : Pow (FrequencyQuotientCoordinates a) ℕ := ⟨coordinatePow a⟩

noncomputable def represent (v : FrequencyQuotientCoordinates a) : AdjoinRoot (monicModulus a) :=
  AdjoinRoot.mk (monicModulus a) (lowPolynomial v.coeff)

theorem represent_scalar (c : K) : represent a (scalar a c) = AdjoinRoot.of (monicModulus a) c := by
  have hp : lowPolynomial (Fin.cons (α := fun _ => K) c (0 : Fin n → K)) = C c := by
    rw [lowPolynomial, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Pi.zero_apply,
      map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  change AdjoinRoot.mk (monicModulus a) (lowPolynomial (Fin.cons c 0)) = _
  rw [hp]
  rfl

@[simp] theorem represent_mul (v w : FrequencyQuotientCoordinates a) :
    represent a (v*w) = represent a v*represent a w :=
  quotientCoordinateProduct_represents a v.coeff w.coeff

private theorem represent_injective [Nontrivial K] : Function.Injective (represent a) := by
  intro v w h
  exact FrequencyQuotientCoordinates.ext (quotientCoordinates_injective a h)

private theorem represent_zero : represent a 0 = 0 := by
  change AdjoinRoot.mk (monicModulus a) (lowPolynomial (0 : Fin (n+1) → K)) = 0
  simp [lowPolynomial]

private theorem represent_add (v w : FrequencyQuotientCoordinates a) :
    represent a (v+w) = represent a v+represent a w := by
  change AdjoinRoot.mk (monicModulus a) (lowPolynomial (v.coeff+w.coeff)) = _
  rw [lowPolynomial_add_commRing, map_add]
  rfl

private theorem represent_smul (c : K) (v : FrequencyQuotientCoordinates a) :
    represent a ⟨c • v.coeff⟩ = AdjoinRoot.of (monicModulus a) c * represent a v := by
  unfold represent
  rw [lowPolynomial_smul_commRing, map_mul]
  rfl

/-- The explicit coefficient operations satisfy the ring laws because
the power-coordinate representation preserves them and is injective. -/
noncomputable instance [Nontrivial K] : CommRing (FrequencyQuotientCoordinates a) := by
  let p := monicModulus a
  have hOne : represent a (1 : FrequencyQuotientCoordinates a) = 1 := by
    change represent a (scalar a 1) = 1
    rw [represent_scalar, map_one]
  have hn (v : FrequencyQuotientCoordinates a) : represent a (-v) = -represent a v := by
    have h := represent_smul a (-1 : K) v
    change represent a ⟨-v.coeff⟩ = _
    simpa only [neg_smul, one_smul, map_neg, map_one, neg_one_mul] using h
  have hs (v w : FrequencyQuotientCoordinates a) : represent a (v-w) = represent a v-represent a w := by
    calc
      represent a (v-w) = represent a (v+-w) := by
        change represent a ⟨v.coeff-w.coeff⟩ = represent a ⟨v.coeff+-w.coeff⟩
        rw [sub_eq_add_neg]
      _ = represent a v-represent a w := by rw [represent_add, hn, sub_eq_add_neg]
  apply (represent_injective a).commRing (represent a)
    (represent_zero a) hOne (represent_add a) (represent_mul a) hn hs
  · intro j v
    change represent a ⟨(j : K) • v.coeff⟩ = _
    rw [represent_smul, map_natCast, nsmul_eq_mul]
  · intro j v
    change represent a ⟨(j : K) • v.coeff⟩ = _
    rw [represent_smul, map_intCast, zsmul_eq_mul]
  · intro v j
    induction j with
    | zero => rw [pow_zero]; exact hOne
    | succ j ih =>
      change represent a ((v ^ j)*v) = _
      rw [represent_mul, ih, pow_succ]
  · intro j
    change represent a (scalar a j) = _
    rw [represent_scalar, map_natCast]
  · intro j
    change represent a (scalar a j) = _
    rw [represent_scalar, map_intCast]

noncomputable def representHom [Nontrivial K] : FrequencyQuotientCoordinates a →+* AdjoinRoot (monicModulus a) where
  toFun := represent a
  map_zero' := represent_zero a
  map_one' := (represent_scalar a 1).trans (map_one _)
  map_add' := represent_add a
  map_mul' := represent_mul a

/-- The base-field coefficients are included as constant representatives. -/
def scalarHom [Nontrivial K] : K →+* FrequencyQuotientCoordinates a where
  toFun := scalar a
  map_zero' := by
    apply represent_injective a
    rw [represent_scalar, represent_zero, map_zero]
  map_one' := rfl
  map_add' c d := by
    apply represent_injective a
    rw [represent_add, represent_scalar, represent_scalar, represent_scalar, map_add]
  map_mul' c d := by
    apply represent_injective a
    rw [represent_mul, represent_scalar, represent_scalar, represent_scalar, map_mul]

/-- Reduced power coordinates of the frequency variable itself. -/
def frequencyRoot : FrequencyQuotientCoordinates a := ⟨shiftReduce a (scalar a 1).coeff⟩

@[simp] theorem represent_frequencyRoot : represent a (frequencyRoot a) = AdjoinRoot.root (monicModulus a) := by
  have h := quotientMulMatrix_represents_multiplication a (scalar a 1).coeff 1
  change represent a (frequencyRoot a) = _ * represent a (scalar a 1) at h
  simpa only [represent_scalar, map_one, mul_one, pow_one] using h

theorem frequencyRoot_mul [Nontrivial K] (v : FrequencyQuotientCoordinates a) :
    frequencyRoot a * v = ⟨shiftReduce a v.coeff⟩ := by
  apply represent_injective a
  rw [represent_mul, represent_frequencyRoot]
  have h := quotientMulMatrix_represents_multiplication a v.coeff 1
  change represent a ⟨shiftReduce a v.coeff⟩ = (AdjoinRoot.root (monicModulus a)) ^ 1 * represent a v at h
  simpa only [pow_one] using h.symm

end FrequencyQuotientCoordinates

namespace FrequencyQuotientCoordinates

variable {F : Type*} [Field F] (a : Fin (n+1) → F)

/-- The inverse of the frequency variable modulo the monic polynomial, stored in
power coordinates. The constant coefficient is the only division. -/
def frequencyRootInv : FrequencyQuotientCoordinates a :=
  ⟨fun i => -(a 0)⁻¹ * Fin.snoc (α := fun _ => F) (fun j : Fin n => a j.succ) 1 i⟩

theorem frequencyRoot_mul_inv (h₀ : a 0 ≠ 0) :
    frequencyRoot a * frequencyRootInv a = 1 := by
  rw [frequencyRoot_mul]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change shiftReduce a (frequencyRootInv a).coeff 0 = (scalar a 1).coeff 0
    simp [shiftReduce, frequencyRootInv, scalar, h₀]
  · change shiftReduce a (frequencyRootInv a).coeff j.succ = (scalar a 1).coeff j.succ
    simp [shiftReduce, frequencyRootInv, scalar]

/-- The frequency unit with an explicit inverse, for evaluating Laurent
polynomials over the finite coordinate ring. -/
def frequencyRootUnit (h₀ : a 0 ≠ 0) : (FrequencyQuotientCoordinates a)ˣ where
  val := frequencyRoot a
  inv := frequencyRootInv a
  val_inv := frequencyRoot_mul_inv a h₀
  inv_val := mul_comm _ _ |>.trans (frequencyRoot_mul_inv a h₀)

end FrequencyQuotientCoordinates

end GarrenBoozer.Generic
