import GarrenBoozer.NearAxis.FreeBinormal
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Extract the scalar conditions from the actual polynomials used in
`curlRow_freeBinormal_of_rawRows`. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Finsupp

noncomputable def transverseCoefficient {K : Type*} [CommSemiring K] (p : DiskPolynomial K) (i j : ℕ) : K :=
  p.coeff (single 0 i + single 1 j)

/-- Eq. (12) at quadratic shape order, with an explicit inverse for
the binormal coefficient. `F` is the degree-one particular curl. -/
theorem secondShapeClosure_coefficients_of_inverse {K : Type*} [CommRing K] (F : DiskPolynomial K)
    (b c c' w h h' inv : K) (hden : 2 * c * w * inv = 1)
    (hEq : F + (C (2 * (c * h' + (2 * b * w - c') * h)) * uPoly - C (2 * c * w * h) * vPoly) = 0) :
    h = transverseCoefficient F 0 1 * inv ∧
      transverseCoefficient F 1 0 + 2 * (c * h' + (2 * b * w - c') * h) = 0 := by
  have hneq : (single 0 1 : Fin 2 →₀ ℕ) ≠ single 1 1 := by
    intro heq
    have h₀ := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
    simp at h₀
  rw [show (uPoly : DiskPolynomial K) = X 0 from rfl, show (vPoly : DiskPolynomial K) = X 1 from rfl,
    C_mul_X_eq_monomial, C_mul_X_eq_monomial] at hEq
  have hx := congrArg (fun f : DiskPolynomial K ↦ transverseCoefficient f 1 0) hEq
  have hy := congrArg (fun f : DiskPolynomial K ↦ transverseCoefficient f 0 1) hEq
  simp only [transverseCoefficient, single_zero, add_zero, zero_add] at hx hy ⊢
  simp [coeff_monomial, hneq, Ne.symm hneq] at hx hy
  refine ⟨?_, hx⟩
  linear_combination -inv*hy-h*hden

/-- Eq. (12) at cubic shape order. In addition to the free coefficient and
the differential condition, `F₀₂` is already forced to vanish. -/
theorem thirdShapeClosure_coefficients_of_inverse {K : Type*} [CommRing K] (F : DiskPolynomial K)
    (b c c' w h h' inv : K) (hden : 6 * c * w * inv = 1)
    (hEq : F + (C (3 * (c * h' + (2 * b * w - c') * h)) * uPoly ^ 2 -
      C (6 * c * w * h) * uPoly * vPoly) = 0) :
    h = transverseCoefficient F 1 1 * inv ∧
      transverseCoefficient F 2 0 + 3 * (c * h' + (2 * b * w - c') * h) = 0 ∧
      transverseCoefficient F 0 2 = 0 := by
  have hneqU : (single 0 2 : Fin 2 →₀ ℕ) ≠ single 0 1 + single 1 1 := by
    intro heq
    have h₀ := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
    simp [Finsupp.add_apply] at h₀
  have hneqV : (single 1 2 : Fin 2 →₀ ℕ) ≠ single 0 1 + single 1 1 := by
    intro heq
    have h₀ := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
    simp [Finsupp.add_apply] at h₀
  have hneqUV : (single 0 2 : Fin 2 →₀ ℕ) ≠ single 1 2 := by
    intro heq
    have h₀ := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
    simp at h₀
  have hcross (a : K) : C a * uPoly * vPoly = monomial (single 0 1 + single 1 1) a := by
    rw [show (uPoly : DiskPolynomial K) = X 0 from rfl, show (vPoly : DiskPolynomial K) = X 1 from rfl,
      C_mul_X_eq_monomial, X, monomial_mul_monomial, mul_one]
  rw [hcross, show (uPoly : DiskPolynomial K) = X 0 from rfl, C_mul_X_pow_eq_monomial] at hEq
  have hx := congrArg (fun f : DiskPolynomial K ↦ transverseCoefficient f 2 0) hEq
  have hxy := congrArg (fun f : DiskPolynomial K ↦ transverseCoefficient f 1 1) hEq
  have hy := congrArg (fun f : DiskPolynomial K ↦ transverseCoefficient f 0 2) hEq
  simp only [transverseCoefficient, single_zero, add_zero, zero_add] at hx hxy hy ⊢
  simp [coeff_monomial, hneqU, hneqUV, Ne.symm hneqU, Ne.symm hneqV] at hx hxy hy
  refine ⟨?_, hx, hy⟩
  linear_combination -inv*hxy-h*hden

theorem secondShapeClosure_coefficients {K : Type*} [Field K] (F : DiskPolynomial K)
    (b c c' w h h' : K) (hden : 2 * c * w ≠ 0)
    (hEq : F + (C (2 * (c * h' + (2 * b * w - c') * h)) * uPoly - C (2 * c * w * h) * vPoly) = 0) :
    h = transverseCoefficient F 0 1 / (2 * c * w) ∧
      transverseCoefficient F 1 0 + 2 * (c * h' + (2 * b * w - c') * h) = 0 := by
  simpa only [div_eq_mul_inv] using secondShapeClosure_coefficients_of_inverse F b c c' w h h' _
    (mul_inv_cancel₀ hden) hEq

theorem thirdShapeClosure_coefficients {K : Type*} [Field K] (F : DiskPolynomial K)
    (b c c' w h h' : K) (hden : 6 * c * w ≠ 0)
    (hEq : F + (C (3 * (c * h' + (2 * b * w - c') * h)) * uPoly ^ 2 -
      C (6 * c * w * h) * uPoly * vPoly) = 0) :
    h = transverseCoefficient F 1 1 / (6 * c * w) ∧
      transverseCoefficient F 2 0 + 3 * (c * h' + (2 * b * w - c') * h) = 0 ∧
      transverseCoefficient F 0 2 = 0 := by
  simpa only [div_eq_mul_inv] using thirdShapeClosure_coefficients_of_inverse F b c c' w h h' _
    (mul_inv_cancel₀ hden) hEq

/-- Quadratic closure directly from the raw covariant rows with a free
`u²` binormal correction. The coefficient equations refer to the particular
shape's curl and allow arbitrary shape terms of degree at least three. -/
theorem secondShapeClosure_of_rawRows {K : Type*} [Field K] (q rHigh : DiskJetData K)
    (a b c c' w h h' p L κ τ : K) (pitch rhsA rhsC : DiskPolynomial K)
    (hq : q.VanishesBelow 1) (hHigh : rHigh.VanishesBelow 3) (hden : 2 * c * w ≠ 0)
    (hpitch : pitch.coeff 0 = w)
    (hU₀ : (q.partial 0 0).coeff 0 = a) (hU₁ : (q.partial 0 1).coeff 0 = b)
    (hV₀ : (q.partial 1 0).coeff 0 = 0) (hV₁ : (q.partial 1 1).coeff 0 = c)
    (hD₁ : homogeneousComponent 1 (q.fieldLine L κ τ pitch 1) =
      C p * uPoly + C (c' - w * b) * vPoly)
    (hA : homogeneousComponent 2 (((q + freeBinormalData 0 h h') + rHigh).rawCovariant L κ τ pitch rhsA 0) = 0)
    (hC : homogeneousComponent 2 (((q + freeBinormalData 0 h h') + rHigh).rawCovariant L κ τ pitch rhsC 1) = 0) :
    let F := q.curlRow 2 L κ τ pitch rhsA rhsC
    h = transverseCoefficient F 0 1 / (2 * c * w) ∧
      transverseCoefficient F 1 0 + 2 * (c * h' + (2 * b * w - c') * h) = 0 := by
  intro F
  apply secondShapeClosure_coefficients F b c c' w h h' hden
  have hr := curlRow_freeBinormal_of_rawRows q rHigh 0 a b c c' w h h' p L κ τ pitch rhsA rhsC
    hq hHigh hpitch hU₀ hU₁ hV₀ hV₁ hD₁ hA hC
  simpa using hr

/-- Cubic closure directly from the raw covariant rows with a free
`u³` binormal correction and arbitrary shape terms of degree at least four. -/
theorem thirdShapeClosure_of_rawRows {K : Type*} [Field K] (q rHigh : DiskJetData K)
    (a b c c' w h h' p L κ τ : K) (pitch rhsA rhsC : DiskPolynomial K)
    (hq : q.VanishesBelow 1) (hHigh : rHigh.VanishesBelow 4) (hden : 6 * c * w ≠ 0)
    (hpitch : pitch.coeff 0 = w)
    (hU₀ : (q.partial 0 0).coeff 0 = a) (hU₁ : (q.partial 0 1).coeff 0 = b)
    (hV₀ : (q.partial 1 0).coeff 0 = 0) (hV₁ : (q.partial 1 1).coeff 0 = c)
    (hD₁ : homogeneousComponent 1 (q.fieldLine L κ τ pitch 1) =
      C p * uPoly + C (c' - w * b) * vPoly)
    (hA : homogeneousComponent 3 (((q + freeBinormalData 1 h h') + rHigh).rawCovariant L κ τ pitch rhsA 0) = 0)
    (hC : homogeneousComponent 3 (((q + freeBinormalData 1 h h') + rHigh).rawCovariant L κ τ pitch rhsC 1) = 0) :
    let F := q.curlRow 3 L κ τ pitch rhsA rhsC
    h = transverseCoefficient F 1 1 / (6 * c * w) ∧
      transverseCoefficient F 2 0 + 3 * (c * h' + (2 * b * w - c') * h) = 0 ∧
      transverseCoefficient F 0 2 = 0 := by
  intro F
  apply thirdShapeClosure_coefficients F b c c' w h h' hden
  have hr := curlRow_freeBinormal_of_rawRows q rHigh 1 a b c c' w h h' p L κ τ pitch rhsA rhsC
    hq hHigh hpitch hU₀ hU₁ hV₀ hV₁ hD₁ hA hC
  norm_num at hr ⊢
  exact hr

end GarrenBoozer.NearAxis
