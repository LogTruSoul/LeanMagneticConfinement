import GarrenBoozer.Geometry.MHD
import GarrenBoozer.NearAxis.JetOrder
import GarrenBoozer.NearAxis.TransverseCurl
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination

/-! The changes to the retained rows under the successive shape updates.
The degree estimates encode which already-computed shape data each row uses. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Matrix
open scoped BigOperators

noncomputable section

variable {K : Type*} [CommRing K]

abbrev ShapeVector (K : Type*) [CommRing K] := Fin 3 → DiskPolynomial K

theorem dot_vanishesBelow {n m : ℕ} {A B : ShapeVector K}
    (hA : ∀ j, VanishesBelow n (A j)) (hB : ∀ j, VanishesBelow m (B j)) :
    VanishesBelow (n + m) (A ⬝ᵥ B) := by
  intro d hd
  simp only [dotProduct, coeff_sum]
  exact Finset.sum_eq_zero (fun i _ ↦ (hA i).mul (hB i) d hd)

theorem dot_homogeneousComponent {n : ℕ} {A B : ShapeVector K}
    (hB : ∀ j, VanishesBelow n (B j)) :
    homogeneousComponent n (A ⬝ᵥ B) = ∑ i, C ((A i).coeff 0) * homogeneousComponent n (B i) := by
  simp only [dotProduct, map_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ homogeneousComponent_mul_of_order (hB i))

/-- Longitudinal update. At the retained order of a transverse covariant row,
only the axis tangent contracts the new transverse derivative. -/
theorem transverseCovariant_shapeUpdate {n : ℕ} (D E ΔD ΔE : ShapeVector K) (L : K)
    (hD₀ : (D 0).coeff 0 = 0) (hD₁ : (D 1).coeff 0 = 0) (hD₂ : (D 2).coeff 0 = L)
    (hΔD : ∀ j, VanishesBelow (n + 1) (ΔD j))
    (hΔE : ∀ j, VanishesBelow n (ΔE j)) :
    homogeneousComponent n ((D + ΔD) ⬝ᵥ (E + ΔE) - D ⬝ᵥ E) =
      C L * homogeneousComponent n (ΔE 2) := by
  have hhigh := dot_vanishesBelow (fun j ↦ vanishesBelow_zero ((E + ΔE) j)) hΔD
  have hz := hhigh.homogeneousComponent_eq_zero (by omega : n < 0 + (n + 1))
  have heq : (D + ΔD) ⬝ᵥ (E + ΔE) - D ⬝ᵥ E = D ⬝ᵥ ΔE + (E + ΔE) ⬝ᵥ ΔD := by
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [heq, map_add, hz, add_zero, dot_homogeneousComponent hΔE]
  simp [Fin.sum_univ_three, hD₀, hD₁, hD₂]

/-- Normal update. At degree `n > 0`, the square of a degree-`n` correction
does not enter the metric row. -/
theorem metric_shapeUpdate {n : ℕ} (hn : 0 < n) (D ΔD : ShapeVector K) (L : K)
    (hD₀ : (D 0).coeff 0 = 0) (hD₁ : (D 1).coeff 0 = 0) (hD₂ : (D 2).coeff 0 = L)
    (hΔD : ∀ j, VanishesBelow n (ΔD j)) :
    homogeneousComponent n ((D + ΔD) ⬝ᵥ (D + ΔD) - D ⬝ᵥ D) =
      C (2 * L) * homogeneousComponent n (ΔD 2) := by
  have hz := (dot_vanishesBelow hΔD hΔD).homogeneousComponent_eq_zero (by omega : n < n + n)
  have heq : (D + ΔD) ⬝ᵥ (D + ΔD) - D ⬝ᵥ D = (D ⬝ᵥ ΔD) + (D ⬝ᵥ ΔD) + ΔD ⬝ᵥ ΔD := by
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [heq, map_add, map_add, hz, add_zero, dot_homogeneousComponent hΔD]
  simp [Fin.sum_univ_three, hD₀, hD₁, hD₂, map_ofNat]
  ring

/-- Binormal update. The change through degree `n` of the Jacobian comes
from the binormal component of the new `v` tangent. -/
theorem jacobian_shapeUpdate {n : ℕ} (U V Φ ΔΦ : ShapeVector K) (Yu Yv : DiskPolynomial K)
    (a L : K) (hU : (U 0).coeff 0 = a) (hV : (V 0).coeff 0 = 0)
    (hΦ₀ : (Φ 0).coeff 0 = 0) (hΦ₂ : (Φ 2).coeff 0 = L)
    (hYu : VanishesBelow n Yu) (hYv : VanishesBelow n Yv)
    (hΔΦ : ∀ j, VanishesBelow (n + 1) (ΔΦ j)) :
    homogeneousComponent n
      (((U + ![0, Yu, 0]) ⨯₃ (V + ![0, Yv, 0])) ⬝ᵥ (Φ + ΔΦ) - (U ⨯₃ V) ⬝ᵥ Φ) =
      C (L * a) * homogeneousComponent n Yv := by
  let A := (U + ![0, Yu, 0]) ⨯₃ (V + ![0, Yv, 0])
  have hΔ := (dot_vanishesBelow (fun i ↦ vanishesBelow_zero (A i)) hΔΦ).homogeneousComponent_eq_zero
    (by omega : n < 0 + (n + 1))
  have heq : A ⬝ᵥ (Φ + ΔΦ) - (U ⨯₃ V) ⬝ᵥ Φ =
      (V 2 * Φ 0 - V 0 * Φ 2) * Yu + (U 0 * Φ 2 - U 2 * Φ 0) * Yv + A ⬝ᵥ ΔΦ := by
    simp [A, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  change homogeneousComponent n (A ⬝ᵥ (Φ + ΔΦ) - (U ⨯₃ V) ⬝ᵥ Φ) = _
  rw [heq, map_add, map_add, hΔ, add_zero,
    homogeneousComponent_mul_of_order hYu, homogeneousComponent_mul_of_order hYv]
  have hUc : constantCoeff (U 0) = a := hU
  have hVc : constantCoeff (V 0) = 0 := hV
  have hΦ₀c : constantCoeff (Φ 0) = 0 := hΦ₀
  have hΦ₂c : constantCoeff (Φ 2) = L := hΦ₂
  simp [hUc, hVc, hΦ₀c, hΦ₂c, ← constantCoeff_eq, mul_comm]

/-- The radial contraction solves the longitudinal step of Eq. (11). -/
theorem longitudinalRecurrence_of_inverse {F : Type*} [CommRing F] {n : ℕ}
    (A C₂ Z : DiskPolynomial F) (L Λ : F)
    (hden : (n : F) * L * Λ = 1) (hZ : Z.IsHomogeneous n)
    (hA : A + C L * pderiv 0 Z = 0) (hC : C₂ + C L * pderiv 1 Z = 0) :
    Z = -(uPoly * A + vPoly * C₂) * C Λ := by
  have hEuler := hZ.sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, nsmul_eq_mul] at hEuler
  have hz : C ((n : F) * L) * Z = -(uPoly * A + vPoly * C₂) := by
    simp only [map_mul, map_natCast]
    linear_combination C L * (-hEuler) + uPoly * hA + vPoly * hC
  have hh := congrArg (· * C Λ) hz
  rw [mul_comm (C ((n : F) * L)) Z, mul_assoc, ← map_mul, hden, map_one, mul_one] at hh
  exact hh

theorem longitudinalRecurrence {F : Type*} [Field F] {n : ℕ} (A C₂ Z : DiskPolynomial F) (L : F)
    (hden : (n : F) * L ≠ 0) (hZ : Z.IsHomogeneous n)
    (hA : A + C L * pderiv 0 Z = 0) (hC : C₂ + C L * pderiv 1 Z = 0) :
    Z = -(uPoly * A + vPoly * C₂) * C (((n : F) * L)⁻¹) :=
  longitudinalRecurrence_of_inverse A C₂ Z L _ (mul_inv_cancel₀ hden) hZ hA hC

/-- Solving the updated metric row gives the normal step of Eq. (11). -/
theorem normalRecurrence_of_inverse {F : Type*} [CommRing F] (S Xₙ : DiskPolynomial F) (L κ Λ : F)
    (hden : 2 * L ^ 2 * κ * Λ = 1) (hS : S - C (2 * L ^ 2 * κ) * Xₙ = 0) :
    Xₙ = S * C Λ := by
  have h := congrArg (· * C Λ) (sub_eq_zero.mp hS).symm
  rw [mul_comm (C (2 * L ^ 2 * κ)) Xₙ, mul_assoc, ← map_mul, hden, map_one, mul_one] at h
  exact h

theorem normalRecurrence {F : Type*} [Field F] (S Xₙ : DiskPolynomial F) (L κ : F)
    (hden : 2 * L ^ 2 * κ ≠ 0) (hS : S - C (2 * L ^ 2 * κ) * Xₙ = 0) :
    Xₙ = S * C ((2 * L ^ 2 * κ)⁻¹) :=
  normalRecurrence_of_inverse S Xₙ L κ _ (mul_inv_cancel₀ hden) hS

/-- The updated Jacobian row fixes the transverse derivative of the binormal
coefficient. Integrating it leaves the free monomial handled by the curl. -/
theorem binormalRecurrence_of_inverse {F : Type*} [CommRing F] (J Y : DiskPolynomial F) (L a Λ : F)
    (hden : L * a * Λ = 1) (hJ : J + C (L * a) * pderiv 1 Y = 0) :
    pderiv 1 Y = -J * C Λ := by
  have hJ' : C (L * a) * pderiv 1 Y = -J := by linear_combination hJ
  have h := congrArg (· * C Λ) hJ'
  rw [mul_comm (C (L * a)) (pderiv 1 Y), mul_assoc, ← map_mul, hden, map_one, mul_one] at h
  exact h

theorem binormalRecurrence {F : Type*} [Field F] (J Y : DiskPolynomial F) (L a : F)
    (hden : L * a ≠ 0) (hJ : J + C (L * a) * pderiv 1 Y = 0) :
    pderiv 1 Y = -J * C ((L * a)⁻¹) :=
  binormalRecurrence_of_inverse J Y L a _ (mul_inv_cancel₀ hden) hJ

end

end GarrenBoozer.NearAxis
