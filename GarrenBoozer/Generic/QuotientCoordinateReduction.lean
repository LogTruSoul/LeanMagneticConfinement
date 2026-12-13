import GarrenBoozer.Generic.FrequencyQuotientEvaluation
import GarrenBoozer.Foundations.GoodReduction

namespace GarrenBoozer.Generic

open Polynomial FrequencyQuotientCoordinates

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- Reduce the coefficients of the monic modulus and its representative
through the same coefficient homomorphism. -/
def FrequencyQuotientCoordinates.coefficientMap [Nontrivial R] [Nontrivial S] (f : R →+* S)
    (a : Fin (n+1) → R) :
    FrequencyQuotientCoordinates a →+* FrequencyQuotientCoordinates (f ∘ a) where
  toFun v := ⟨f ∘ v.coeff⟩
  map_zero' := by ext i; exact map_zero f
  map_add' v w := by ext i; exact map_add f _ _
  map_one' := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact map_one f
    · exact map_zero f
  map_mul' v w := by
    ext i
    change f (quotientCoordinateProduct a v.coeff w.coeff i) = _
    simp only [quotientCoordinateProduct,map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [show f (quotientMulMatrix a v.coeff i j) =
      quotientMulMatrix (f ∘ a) (f ∘ v.coeff) i j from
      congrFun (congrFun (quotientMulMatrix_map f a v.coeff) i) j]
    rfl

@[simp] theorem FrequencyQuotientCoordinates.coefficientMap_scalar [Nontrivial R] [Nontrivial S]
    (f : R →+* S) (a : Fin (n+1) → R) (c : R) :
    coefficientMap f a (scalar a c) = scalar (f ∘ a) (f c) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact map_zero f

@[simp] theorem FrequencyQuotientCoordinates.coefficientMap_root [Nontrivial R] [Nontrivial S]
    (f : R →+* S) (a : Fin (n+1) → R) :
    coefficientMap f a (frequencyRoot a) = frequencyRoot (f ∘ a) := by
  have hs (v : Fin (n+1) → R) :
      f ∘ shiftReduce a v = shiftReduce (f ∘ a) (f ∘ v) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [shiftReduce]
  have hc : f ∘ (scalar a 1).coeff = (scalar (f ∘ a) 1).coeff := by
    have h := congrArg FrequencyQuotientCoordinates.coeff (coefficientMap_scalar f a 1)
    change f ∘ (scalar a 1).coeff = (scalar (f ∘ a) (f 1)).coeff at h
    rwa [map_one] at h
  apply FrequencyQuotientCoordinates.ext
  change f ∘ shiftReduce a (scalar a 1).coeff = shiftReduce (f ∘ a) (scalar (f ∘ a) 1).coeff
  rw [hs,hc]

private def rootInverseWith (a : Fin (n+1) → R) (c : R) : FrequencyQuotientCoordinates a :=
  ⟨fun i => -c * Fin.snoc (α := fun _ => R) (fun j : Fin n => a j.succ) 1 i⟩

def FrequencyQuotientCoordinates.frequencyRootUnitWith [Nontrivial R] (a : Fin (n+1) → R)
    (c : R) (hc : a 0*c = 1) : (FrequencyQuotientCoordinates a)ˣ := by
  have hh : frequencyRoot a * rootInverseWith a c = 1 := by
    rw [frequencyRoot_mul]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change shiftReduce a (rootInverseWith a c).coeff 0 = (scalar a 1).coeff 0
      simp [shiftReduce,rootInverseWith,scalar,mul_comm c,hc]
    · change shiftReduce a (rootInverseWith a c).coeff j.succ = (scalar a 1).coeff j.succ
      simp [shiftReduce,rootInverseWith,scalar]
  exact ⟨frequencyRoot a,rootInverseWith a c,hh,(mul_comm _ _).trans hh⟩

theorem eval₂_frequencyCoordinateMap [Nontrivial R] [Nontrivial S]
    (f : R →+* S) (a : Fin (n+1) → R) (d : (FrequencyQuotientCoordinates a)ˣ)
    (q : LaurentPolynomial R) :
    coefficientMap f a (LaurentPolynomial.eval₂ (scalarHom a) d q) =
      LaurentPolynomial.eval₂ (scalarHom (f ∘ a)) (Units.map (coefficientMap f a).toMonoidHom d)
        (AddMonoidAlgebra.mapRingHom ℤ f q) := by
  induction q using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add]
  | C_mul_T j c =>
    have hC : (AddMonoidAlgebra.mapRingHom ℤ f) (LaurentPolynomial.C c) = LaurentPolynomial.C (f c) := by
      change (AddMonoidAlgebra.mapRingHom ℤ f) (AddMonoidAlgebra.single 0 c) = _
      rw [AddMonoidAlgebra.mapRingHom_single]
      rfl
    have hT : (AddMonoidAlgebra.mapRingHom ℤ f) (LaurentPolynomial.T j) =
        (LaurentPolynomial.T j : LaurentPolynomial S) := by
      simp only [LaurentPolynomial.T,AddMonoidAlgebra.mapRingHom_single,map_one]
    simp only [map_mul,hC,hT,LaurentPolynomial.eval₂_C,LaurentPolynomial.eval₂_T]
    congr 1
    · exact coefficientMap_scalar f a c
    · change (Units.map (coefficientMap f a).toMonoidHom (d^j)).val = _
      rw [map_zpow]

theorem coordinateNorm_map [Nontrivial R] {K : Type*} [Field K]
    (f : R →+* K) (a : Fin (n+1) → R) (d : (FrequencyQuotientCoordinates a)ˣ)
    (hd : d.val = frequencyRoot a) (h₀ : f (a 0) ≠ 0) (q : LaurentPolynomial R) :
    f (quotientMulMatrix a (LaurentPolynomial.eval₂ (scalarHom a) d q).coeff).det =
      (quotientMulMatrix (f ∘ a) (coordinateLaurentEvaluation (f ∘ a) h₀
        (AddMonoidAlgebra.mapRingHom ℤ f q)).coeff).det := by
  have hu : Units.map (coefficientMap f a).toMonoidHom d = frequencyRootUnit (f ∘ a) h₀ := by
    apply Units.ext
    change coefficientMap f a d.val = frequencyRoot (f ∘ a)
    rw [hd,coefficientMap_root]
  have h := eval₂_frequencyCoordinateMap f a d q
  rw [hu] at h
  change coefficientMap f a _ = coordinateLaurentEvaluation (f ∘ a) h₀ _ at h
  have hV := congrArg FrequencyQuotientCoordinates.coeff h
  change f ∘ _ = _ at hV
  rw [f.map_det,show f.mapMatrix _ = _ from quotientMulMatrix_map f _ _,hV]

/-- A nonzero finite-field norm lifts once the same localized modulus and
Laurent representative have been checked on both sides. -/
theorem localized_coordinateNorm_ne_zero {A K F : Type*} [CommRing A] [Field K] [Field F]
    (red : A →+* F) (exact : A →+* K) (hExact : Function.Injective exact)
    (a : Fin (n+1) → GoodReductionRing red) (q : LaurentPolynomial (GoodReductionRing red))
    (h₀ : GoodReductionRing.residue red (a 0) ≠ 0)
    (hNorm : (quotientMulMatrix (GoodReductionRing.residue red ∘ a)
      (coordinateLaurentEvaluation (GoodReductionRing.residue red ∘ a) h₀
        (AddMonoidAlgebra.mapRingHom ℤ (GoodReductionRing.residue red) q)).coeff).det ≠ 0) :
    (quotientMulMatrix (GoodReductionRing.exactValue red exact hExact ∘ a)
      (coordinateLaurentEvaluation (GoodReductionRing.exactValue red exact hExact ∘ a)
        (GoodReductionRing.exactValue_ne_zero_of_residue_ne_zero red exact hExact h₀)
        (AddMonoidAlgebra.mapRingHom ℤ (GoodReductionRing.exactValue red exact hExact) q)).coeff).det ≠ 0 := by
  let c := GoodReductionRing.inverse red (a 0) h₀
  have hc : a 0*c = 1 := by
    let u := (GoodReductionRing.isUnit_of_residue_ne_zero red (a 0) h₀).unit
    rw [show a 0 = (↑u : GoodReductionRing red) from (IsUnit.unit_spec _).symm]
    exact u.mul_inv
  let d := frequencyRootUnitWith a c hc
  have hd : d.val = frequencyRoot a := rfl
  let N := (quotientMulMatrix a (LaurentPolynomial.eval₂ (scalarHom a) d q).coeff).det
  rw [← coordinateNorm_map (GoodReductionRing.residue red) a d hd h₀ q] at hNorm
  change GoodReductionRing.residue red N ≠ 0 at hNorm
  have hN : N ≠ 0 := fun hz => hNorm (by rw [hz,map_zero])
  rw [← coordinateNorm_map (GoodReductionRing.exactValue red exact hExact) a d hd _ q]
  exact fun hz => hN (GoodReductionRing.exactValue_injective red exact hExact (hz.trans (map_zero _).symm))

end

end GarrenBoozer.Generic
