import GarrenBoozer.NearAxis.TriangularEvaluator
import GarrenBoozer.NearAxis.ResidualVariation
import GarrenBoozer.NearAxis.FreeBinormal
import GarrenBoozer.NearAxis.ClosureCoefficients

/-! Changing the scalar ring commutes with both transverse shape solves.
This also covers specialization maps under which some polynomial
coefficients become zero. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_primitiveVWith (f : R →+* S) (inv : ℕ → R) (p : DiskPolynomial R) :
    MvPolynomial.map f (primitiveVWith inv p) =
      primitiveVWith (f ∘ inv) (MvPolynomial.map f p) := by
  unfold primitiveVWith
  rw [map_sum]
  simp only [map_monomial, map_mul, coeff_map, Function.comp_apply]
  symm
  apply Finset.sum_subset (support_map_subset _ _)
  intro d _ hd
  have hz : (MvPolynomial.map f p).coeff d = 0 := notMem_support_iff.mp hd
  simp only [coeff_map] at hz
  rw [hz, zero_mul, monomial_zero]

theorem map_diskHomogeneousComponent (f : R →+* S) (n : ℕ) (p : DiskPolynomial R) :
    MvPolynomial.map f (homogeneousComponent n p) = homogeneousComponent n (MvPolynomial.map f p) := by
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree = n <;> simp [coeff_map, coeff_homogeneousComponent, ha]

@[simp] theorem DiskJetData.map_add (f : R →+* S) (q r : DiskJetData R) :
    (q+r).map f = q.map f+r.map f := by
  apply congrArg₂ DiskJetData.mk <;> funext j <;> simp [DiskJetData.map]

theorem map_singleShapeTerm (f : R →+* S)
    (D : DiskPolynomial R → DiskPolynomial R) (D' : DiskPolynomial S → DiskPolynomial S)
    (hD : ∀ p, MvPolynomial.map f (D p) = D' (MvPolynomial.map f p))
    (i : Fin 3) (p : DiskPolynomial R) :
    (singleShapeTerm D i p).map f = singleShapeTerm D' i (MvPolynomial.map f p) := by
  apply congrArg₂ DiskJetData.mk <;> funext j <;> by_cases hj : j = i <;>
    simp [singleShapeTerm, hj, hD]

theorem map_freeBinormalData (f : R →+* S) (n : ℕ) (h h' : R) :
    (freeBinormalData n h h').map f = freeBinormalData n (f h) (f h') := by
  apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;>
    simp [freeBinormalData, uPoly, map_pow]

theorem map_diskCurlRow (f : R →+* S) (n : ℕ) (q : DiskJetData R)
    (L κ τ : R) (pitch A B : DiskPolynomial R) :
    MvPolynomial.map f (q.curlRow n L κ τ pitch A B) =
      (q.map f).curlRow n (f L) (f κ) (f τ) (MvPolynomial.map f pitch)
        (MvPolynomial.map f A) (MvPolynomial.map f B) := by
  simp [DiskJetData.curlRow, transverseCurl, ← pderiv_map, map_diskHomogeneousComponent]

theorem map_transverseCoefficient (f : R →+* S) (p : DiskPolynomial R) (i j : ℕ) :
    f (transverseCoefficient p i j) = transverseCoefficient (MvPolynomial.map f p) i j := by
  simp [transverseCoefficient, coeff_map]

theorem map_triangularShapeCoefficients (f : R →+* S) {n : ℕ} (q : DiskJetData R)
    (D : DiskPolynomial R → DiskPolynomial R) (D' : DiskPolynomial S → DiskPolynomial S)
    (hD : ∀ p, MvPolynomial.map f (D p) = D' (MvPolynomial.map f p))
    (L κ τ ΛZ ΛX ΛY h : R) (inv : ℕ → R) (p A B M J : DiskPolynomial R) :
    let (z, x, y) := triangularShapeCoefficients (n := n) q D L κ τ ΛZ ΛX ΛY h inv p A B M J
    (MvPolynomial.map f z, MvPolynomial.map f x, MvPolynomial.map f y) =
      triangularShapeCoefficients (n := n) (q.map f) D' (f L) (f κ) (f τ) (f ΛZ)
        (f ΛX) (f ΛY) (f h) (f ∘ inv) (MvPolynomial.map f p) (MvPolynomial.map f A)
        (MvPolynomial.map f B) (MvPolynomial.map f M) (MvPolynomial.map f J) := by
  simp [triangularShapeCoefficients, map_primitiveVWith, map_singleShapeTerm f D D' hD,
    map_diskHomogeneousComponent, uPoly, vPoly]

end

end GarrenBoozer.NearAxis
