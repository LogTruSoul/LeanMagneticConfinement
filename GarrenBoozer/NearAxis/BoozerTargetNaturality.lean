import GarrenBoozer.NearAxis.BoozerProfileAssembly

namespace GarrenBoozer.NearAxis

open MvPolynomial
open scoped BigOperators

/-- Finite inversion with the reciprocal of the axis value supplied.
This allows the same expression to be formed in a trace ring. -/
noncomputable def transverseInverseWith {K : Type*} [CommRing K]
    (n : ℕ) (p : DiskPolynomial K) (r : K) : DiskPolynomial K :=
  C r * ∑ j ∈ Finset.range (n+1), (-(C r*(p-C (p.coeff 0))))^j

theorem transverseInverseWith_eq {K : Type*} [Field K] (n : ℕ) (p : DiskPolynomial K) :
    transverseInverseWith n p (p.coeff 0)⁻¹ = transverseInverse n p := rfl

@[simp] theorem map_transverseInverseWith {K R : Type*} [CommRing K] [CommRing R]
    (f : K →+* R) (n : ℕ) (p : DiskPolynomial K) (r : K) :
    MvPolynomial.map f (transverseInverseWith n p r) =
      transverseInverseWith n (MvPolynomial.map f p) (f r) := by
  simp only [transverseInverseWith, map_mul, map_sum, map_C, map_pow, map_neg, map_sub, coeff_map]

@[simp] theorem diskPolynomial_map_truncate {K R : Type*} [CommSemiring K] [CommSemiring R]
    (f : K →+* R) (n : ℕ) (p : DiskPolynomial K) :
    MvPolynomial.map f (truncate n p) = truncate n (MvPolynomial.map f p) := by
  ext a
  simp only [coeff_map, coeff_truncate]
  split <;> simp

noncomputable section

/-- Compute the four geometric targets using the finite radial
profiles and Taylor polynomials of strength and radial covector.
The formula applies in any coefficient ring with a supplied axis
reciprocal of the field strength. -/
def boozerTargetsFromRadialCoefficients {K : Type*} [CommRing K]
    (B₀ ι₀ ι₂ I₂ I₄ G₀ G₂ G₄ reciprocal : K) (β b : DiskPolynomial K) :
    Fin 4 → DiskPolynomial K :=
  let q : DiskPolynomial K := uPoly^2+vPoly^2
  let I := C I₂+C I₄*q
  let G := C G₀+C G₂*q+C G₄*q^2
  let H := G+(truncate 2 ((C ι₀+C ι₂*q)*I))*q
  let t := H*transverseInverseWith 3 (b*b) (reciprocal*reciprocal)
  let s := H*transverseInverseWith 3 b reciprocal
  ![C B₀*t,s*s,t*(C B₀*(β*X 0)-I*X 1),t*(C B₀*(β*X 1)+I*X 0)]

theorem map_boozerTargetsFromRadialCoefficients {K R : Type*} [CommRing K] [CommRing R]
    (f : K →+* R) (B₀ ι₀ ι₂ I₂ I₄ G₀ G₂ G₄ reciprocal : K)
    (β b : DiskPolynomial K) (i : Fin 4) :
    MvPolynomial.map f (boozerTargetsFromRadialCoefficients B₀ ι₀ ι₂ I₂ I₄ G₀ G₂ G₄ reciprocal β b i) =
      boozerTargetsFromRadialCoefficients (f B₀) (f ι₀) (f ι₂) (f I₂) (f I₄) (f G₀) (f G₂) (f G₄)
        (f reciprocal) (MvPolynomial.map f β) (MvPolynomial.map f b) i := by
  fin_cases i <;> simp [boozerTargetsFromRadialCoefficients, uPoly, vPoly]

/-- The ring expression computes the actual one-sided and transverse
Taylor profiles used in the physical geometric equations. -/
theorem boozerTargetsFromRadialCoefficients_actual
    (ι I G : ℝ → ℝ) (β b : Geometry.Vec3 ℝ → ℝ) (B₀ φ a : ℝ) :
    let scale := fun q : ℝ => B₀*q/2
    let f₂ (f : ℝ → ℝ) := iteratedDerivWithin 1 (f ∘ scale) (Set.Icc 0 a) 0
    let f₄ (f : ℝ → ℝ) := iteratedDerivWithin 2 (f ∘ scale) (Set.Icc 0 a) 0/2
    let bJet := diskTaylor (b ∘ transverseSlice φ) 3
    let βJet := diskTaylor (β ∘ transverseSlice φ) 2
    boozerTargetsFromRadialCoefficients B₀ (ι 0) (f₂ ι) (f₂ I) (f₄ I) (G 0) (f₂ G) (f₄ G)
      (b (transverseSlice φ 0))⁻¹ βJet bJet =
        boozerGeometricTargetsTaylor ι I G β b B₀ φ a := by
  intro scale f₂ f₄ bJet βJet
  have hb : bJet.coeff 0 = b (transverseSlice φ 0) := diskTaylor_coeff_zero _ _
  have hbb : (bJet*bJet).coeff 0 = b (transverseSlice φ 0)*b (transverseSlice φ 0) := by
    change constantCoeff (bJet*bJet) = _
    rw [map_mul]
    exact congrArg₂ (· * ·) hb hb
  have hi : (b (transverseSlice φ 0))⁻¹*(b (transverseSlice φ 0))⁻¹ = ((bJet*bJet).coeff 0)⁻¹ := by
    rw [hbb, mul_inv_rev]
  rw [← hb] at hi ⊢
  funext i
  fin_cases i <;> simp [boozerTargetsFromRadialCoefficients, boozerGeometricTargetsTaylor,
    boozerFluxCombinationTaylor, f₂, f₄, scale, bJet, βJet, radiusSquaredPolynomial,
    uPoly, vPoly, hi, transverseInverseWith_eq]

end

end GarrenBoozer.NearAxis
