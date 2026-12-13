import GarrenBoozer.NearAxis.PeanoResidualRows
import Mathlib.Algebra.Ring.GeomSum

/-! Inversion of finite transverse jets with nonzero axis value. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial
open scoped BigOperators

noncomputable section

private def normalizedNonconstant {K : Type*} [Field K] (p : DiskPolynomial K) : DiskPolynomial K :=
  C ((p.coeff 0)⁻¹) * (p - C (p.coeff 0))

/-- A representative for the inverse in the transverse quotient.
The two polynomials agree after truncation even if the representative's
degree exceeds the requested order. -/
def transverseInverse {K : Type*} [Field K] (n : ℕ) (p : DiskPolynomial K) : DiskPolynomial K :=
  C ((p.coeff 0)⁻¹) * ∑ j ∈ Finset.range (n+1), (-normalizedNonconstant p)^j

private theorem normalizedNonconstant_order {K : Type*} [Field K] (p : DiskPolynomial K) :
    VanishesBelow 1 (-normalizedNonconstant p) := by
  intro d hd
  have hzero : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
  subst d
  change constantCoeff (-normalizedNonconstant p) = 0
  have hc : constantCoeff p = p.coeff 0 := rfl
  simp [normalizedNonconstant, hc]

private theorem VanishesBelow.one_power {K : Type*} [CommSemiring K] {p : DiskPolynomial K}
    (h : VanishesBelow 1 p) (n : ℕ) : VanishesBelow n (p^n) := by
  induction n with
  | zero => exact vanishesBelow_zero _
  | succ k hk =>
    rw [pow_succ]
    exact hk.mul h

/-- The inverse product agrees with one through exactly the requested order. -/
theorem transverseInverse_correct {K : Type*} [Field K] (n : ℕ) (p : DiskPolynomial K)
    (hp : p.coeff 0 ≠ 0) : JetEq n (transverseInverse n p*p) 1 := by
  let r := normalizedNonconstant p
  have hprod : C ((p.coeff 0)⁻¹) * p = 1 - -r := by
    dsimp [r, normalizedNonconstant]
    rw [mul_sub, ← map_mul, inv_mul_cancel₀ hp, map_one]
    ring
  have hsum : transverseInverse n p*p = 1 - (-r)^(n+1) := by
    unfold transverseInverse
    calc
      _ = (∑ j ∈ Finset.range (n+1), (-r)^j) * (C ((p.coeff 0)⁻¹) * p) := by
        rw [mul_comm (C ((p.coeff 0)⁻¹)), mul_assoc]
      _ = _ := by rw [hprod, geom_sum_mul_neg]
  intro d hd
  have hz := ((normalizedNonconstant_order p).one_power (n+1)) d (by omega)
  rw [hsum, coeff_sub, show ((-r)^(n+1)).coeff d = 0 from hz, sub_zero]

/-- Any proposed inverse verified by its product has the same retained
coefficients as the canonical finite inverse. -/
theorem transverseInverse_agrees {K : Type*} [Field K] {n : ℕ} {p candidate : DiskPolynomial K}
    (hp : p.coeff 0 ≠ 0) (h : JetEq n (candidate*p) 1) :
    JetEq n (transverseInverse n p) candidate := by
  intro a ha
  have h₁ := (h.mul (show JetEq n (transverseInverse n p) (transverseInverse n p) from
    fun _ _ => rfl)) a ha
  have h₂ := ((transverseInverse_correct n p hp).mul
    (show JetEq n candidate candidate from fun _ _ => rfl)) a ha
  calc
    (transverseInverse n p).coeff a = ((candidate*p)*transverseInverse n p).coeff a := by
      simpa only [one_mul] using h₁.symm
    _ = ((transverseInverse n p*p)*candidate).coeff a := by ac_rfl
    _ = candidate.coeff a := by simpa only [one_mul] using h₂

/-- Squaring a finite inverse gives the finite inverse of the square. -/
theorem transverseInverse_square {K : Type*} [Field K] (n : ℕ) (p : DiskPolynomial K)
    (hp : p.coeff 0 ≠ 0) :
    JetEq n (transverseInverse n (p*p)) (transverseInverse n p*transverseInverse n p) := by
  have hpp : (p*p).coeff 0 ≠ 0 := by
    change constantCoeff (p*p) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hp hp
  have h := transverseInverse_correct n p hp
  apply transverseInverse_agrees hpp
  have he : (transverseInverse n p*transverseInverse n p)*(p*p) =
      (transverseInverse n p*p)*(transverseInverse n p*p) := by ac_rfl
  rw [he]
  simpa only [mul_one] using h.mul h

/-- The same algebraic inverse gives the genuine quotient of functions
having Peano expansions at the axis. -/
theorem PeanoJet.div_by_transverseInverse {n : ℕ} {f g : Transverse → ℝ}
    {p q : DiskPolynomial ℝ} (hf : PeanoJet n f p) (hg : PeanoJet n g q)
    (hcont : ContinuousAt g 0) (hg₀ : g 0 ≠ 0) (hq₀ : q.coeff 0 ≠ 0) :
    PeanoJet n (f/g) (p*transverseInverse n q) := by
  apply hf.div hg hcont hg₀
  rw [mul_assoc]
  have he : JetEq n p p := fun _ _ => rfl
  simpa only [mul_one] using he.mul (transverseInverse_correct n q hq₀)

end

end GarrenBoozer.NearAxis
