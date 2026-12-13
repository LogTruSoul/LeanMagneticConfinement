import GarrenBoozer.NearAxis.FrenetPolynomialRows
import GarrenBoozer.NearAxis.HomogeneousPrimitive

/-! The ordered elimination in the polynomial form of the disk equations.
Here `n+1` is the new shape degree, so the paper uses `n=1,2`. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

variable {K : Type*} [CommRing K]

/-- The three successive solves of Eq. (11) from the vanishing raw rows,
using the residual with only the previously determined terms inserted. -/
theorem triangularRecurrence_of_rawRows_inverse {n : ℕ} (hn : 0 < n) (q z x y : DiskJetData K)
    (a L κ τ ΛZ ΛX ΛY : K) (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial K)
    (hq : q.VanishesBelow 1) (hz : z.VanishesBelow (n + 1))
    (hx : x.VanishesBelow (n + 1)) (hy : y.VanishesBelow (n + 1))
    (hXz : x.shape 2 = 0) (hXzφ : x.toroidal 2 = 0)
    (hYx : y.shape 0 = 0) (hYz : y.shape 2 = 0) (hYzφ : y.toroidal 2 = 0)
    (hu : (q.partial 0 0).coeff 0 = a) (hv : (q.partial 1 0).coeff 0 = 0)
    (hdenZ : (↑(n + 1) : K) * L * ΛZ = 1) (hdenX : 2 * L ^ 2 * κ * ΛX = 1)
    (hdenY : L * a * ΛY = 1)
    (hA : homogeneousComponent n (((q + z + x) + y).rawCovariant L κ τ pitch rhsA 0) = 0)
    (hC : homogeneousComponent n (((q + z + x) + y).rawCovariant L κ τ pitch rhsC 1) = 0)
    (hS : homogeneousComponent (n + 1) (((q + z + x) + y).rawMetric L κ τ pitch rhsS) = 0)
    (hJ : homogeneousComponent n (((q + z + x) + y).rawJacobian L κ τ rhsJ) = 0) :
    let A := homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0)
    let C₂ := homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1)
    let S := homogeneousComponent (n + 1) ((q + z).rawMetric L κ τ pitch rhsS)
    let J := homogeneousComponent n ((q + z + x).rawJacobian L κ τ rhsJ)
    homogeneousComponent (n + 1) (z.shape 2) = -(uPoly * A + vPoly * C₂) * C ΛZ ∧
      homogeneousComponent (n + 1) (x.shape 0) = S * C ΛX ∧
      pderiv 1 (homogeneousComponent (n + 1) (y.shape 1)) = -J * C ΛY := by
  intro A C₂ S J
  have hUpdateA := DiskJetData.rawCovariant_update hq (hz.add (hx.add hy)) L κ τ pitch rhsA 0
  have hUpdateC := DiskJetData.rawCovariant_update hq (hz.add (hx.add hy)) L κ τ pitch rhsC 1
  rw [← DiskJetData.add_assoc, ← DiskJetData.add_assoc, hA] at hUpdateA
  rw [← DiskJetData.add_assoc, ← DiskJetData.add_assoc, hC] at hUpdateC
  simp only [DiskJetData.shape_add, Pi.add_apply, hXz, hYz, add_zero] at hUpdateA hUpdateC
  have hZ := longitudinalRecurrence_of_inverse A C₂ _ L ΛZ hdenZ (homogeneousComponent_isHomogeneous _ _)
    hUpdateA.symm hUpdateC.symm
  refine ⟨hZ, ?_, ?_⟩
  · have hqz := hq.add (hz.mono (by omega : 1 ≤ n + 1))
    have hOff₂ : (x + y).shape 2 = 0 := by simp [hXz, hYz]
    have hOff₂φ : (x + y).toroidal 2 = 0 := by simp [hXzφ, hYzφ]
    have hUpdateS := DiskJetData.rawMetric_update (Nat.succ_pos n) hqz (hx.add hy)
      hOff₂ hOff₂φ L κ τ pitch rhsS
    rw [← DiskJetData.add_assoc, hS] at hUpdateS
    simp only [DiskJetData.shape_add, Pi.add_apply, hYx, add_zero] at hUpdateS
    exact normalRecurrence_of_inverse S _ L κ ΛX hdenX hUpdateS.symm
  · have hqzx := (hq.add (hz.mono (by omega : 1 ≤ n + 1))).add (hx.mono (by omega : 1 ≤ n + 1))
    have hx₂ := hx.mono (by omega : 2 ≤ n + 1)
    have hz₂ := hz.mono (by omega : 2 ≤ n + 1)
    have hu₀ : ((q + z + x).partial 0 0).coeff 0 = a := by
      rw [DiskJetData.partial_axis_add hx₂, DiskJetData.partial_axis_add hz₂, hu]
    have hv₀ : ((q + z + x).partial 1 0).coeff 0 = 0 := by
      rw [DiskJetData.partial_axis_add hx₂, DiskJetData.partial_axis_add hz₂, hv]
    have hUpdateJ := DiskJetData.rawJacobian_update hqzx hy hYx hYz a L κ τ rhsJ hu₀ hv₀
    rw [hJ] at hUpdateJ
    exact binormalRecurrence_of_inverse J _ L a ΛY hdenY hUpdateJ.symm

/-- The ordered solve over a field is the inverse-witness recurrence
with each inverse supplied by its nonzero denominator. -/
theorem triangularRecurrence_of_rawRows {F : Type*} [Field F] {n : ℕ} (hn : 0 < n)
    (q z x y : DiskJetData F) (a L κ τ : F) (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial F)
    (hq : q.VanishesBelow 1) (hz : z.VanishesBelow (n + 1))
    (hx : x.VanishesBelow (n + 1)) (hy : y.VanishesBelow (n + 1))
    (hXz : x.shape 2 = 0) (hXzφ : x.toroidal 2 = 0)
    (hYx : y.shape 0 = 0) (hYz : y.shape 2 = 0) (hYzφ : y.toroidal 2 = 0)
    (hu : (q.partial 0 0).coeff 0 = a) (hv : (q.partial 1 0).coeff 0 = 0)
    (hdenZ : (↑(n + 1) : F) * L ≠ 0) (hdenX : 2 * L ^ 2 * κ ≠ 0) (hdenY : L * a ≠ 0)
    (hA : homogeneousComponent n (((q + z + x) + y).rawCovariant L κ τ pitch rhsA 0) = 0)
    (hC : homogeneousComponent n (((q + z + x) + y).rawCovariant L κ τ pitch rhsC 1) = 0)
    (hS : homogeneousComponent (n + 1) (((q + z + x) + y).rawMetric L κ τ pitch rhsS) = 0)
    (hJ : homogeneousComponent n (((q + z + x) + y).rawJacobian L κ τ rhsJ) = 0) :
    let A := homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0)
    let C₂ := homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1)
    let S := homogeneousComponent (n + 1) ((q + z).rawMetric L κ τ pitch rhsS)
    let J := homogeneousComponent n ((q + z + x).rawJacobian L κ τ rhsJ)
    homogeneousComponent (n + 1) (z.shape 2) = -(uPoly * A + vPoly * C₂) * C (((↑(n + 1) : F) * L)⁻¹) ∧
      homogeneousComponent (n + 1) (x.shape 0) = S * C ((2 * L ^ 2 * κ)⁻¹) ∧
      pderiv 1 (homogeneousComponent (n + 1) (y.shape 1)) = -J * C ((L * a)⁻¹) :=
  triangularRecurrence_of_rawRows_inverse hn q z x y a L κ τ _ _ _ pitch rhsA rhsC rhsS rhsJ
    hq hz hx hy hXz hXzφ hYx hYz hYzφ hu hv (mul_inv_cancel₀ hdenZ) (mul_inv_cancel₀ hdenX)
    (mul_inv_cancel₀ hdenY) hA hC hS hJ

/-- Vanishing raw covariant rows of the full shape enforce the retained
transverse curl even after omitting all higher shape degrees. -/
theorem retainedCurl_of_rawRows {q r : DiskJetData K} {n : ℕ} (hq : q.VanishesBelow 1)
    (hr : r.VanishesBelow (n + 1)) (L κ τ : K) (pitch rhsA rhsC : DiskPolynomial K)
    (hA : homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhsA 0) = 0)
    (hC : homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhsC 1) = 0) :
    transverseCurl (homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0))
      (homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1)) = 0 := by
  have h := DiskJetData.rawCurl_ignoreHigher hq hr L κ τ pitch rhsA rhsC
  rw [hA, hC] at h
  simpa [transverseCurl] using h.symm

end

end GarrenBoozer.NearAxis
