import GarrenBoozer.NearAxis.PressureParticular
import GarrenBoozer.NearAxis.PressureMean

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

private theorem angularDerivative_subtract {K : Type*} [CommRing K] (p q : DiskPolynomial K) :
    angularDerivative (p-q) = angularDerivative p-angularDerivative q := by
  unfold angularDerivative
  simp only [map_sub, mul_sub]
  abel

private theorem zero_quadratic_angular_data {K : Type*} [Field K] [CharZero K]
    (b0 bu bv buu buv bvv w : K) (hw : w ≠ 0)
    (h : JetEq 2 (C w * angularDerivative
      (C b0+(C bu*uPoly+C bv*vPoly)+(C buu*uPoly^2+C buv*uPoly*vPoly+C bvv*vPoly^2))) 0) :
    bu = 0 ∧ bv = 0 ∧ buv = 0 ∧ bvv = buu := by
  let B : DiskPolynomial K :=
    C b0+(C bu*uPoly+C bv*vPoly)+(C buu*uPoly^2+C buv*uPoly*vPoly+C bvv*vPoly^2)
  have hVan : VanishesBelow 3 (C w * angularDerivative B) := fun a ha => by
    simpa [B] using h a (by omega)
  have hRay (v : Fin 2 → K) (k : ℕ) (hk : k < 3) :
      (diskRayHom v (C w * angularDerivative B)).coeff k = 0 := by
    rw [diskRayHom_coefficient, hVan.homogeneousComponent_eq_zero hk, map_zero]
  have hB : angularDerivative B =
      (C bv*uPoly-C bu*vPoly) +
        (C buv*(uPoly^2-vPoly^2)+C (2*(bvv-buu))*uPoly*vPoly) := by
    simp [B, angularDerivative, pderiv_X, map_mul, map_sub, map_ofNat]
    ring
  have h₁ := hRay ![1,0] 1 (by decide)
  have h₂ := hRay ![0,1] 1 (by decide)
  have h₃ := hRay ![1,0] 2 (by decide)
  have h₄ := hRay ![1,1] 2 (by decide)
  have hC (v : Fin 2 → K) : diskRayHom v (C w) = Polynomial.C w := by simp [diskRayHom]
  simp only [hB, map_mul, hC, Polynomial.coeff_C_mul] at h₁ h₂ h₃ h₄
  have hBV := (mul_eq_zero.mp h₁).resolve_left hw
  have hBU := (mul_eq_zero.mp h₂).resolve_left hw
  have hBUV := (mul_eq_zero.mp h₃).resolve_left hw
  have hBUUVV := (mul_eq_zero.mp h₄).resolve_left hw
  have hOne : AddMonoidAlgebra.coeff (1 : Polynomial K) 2 = 0 := Polynomial.coeff_one
  norm_num [diskRayHom, uPoly, vPoly, coeff_two_product, coeff_one_product,
    Polynomial.coeff_X, hOne, pow_two] at hBV hBU hBUV hBUUVV
  exact ⟨hBU, hBV, hBUV, sub_eq_zero.mp hBUUVV⟩

/-- The actual quadratic β data are the manuscript's particular solution
for the normalized pressure equation once their flux mean is specified. -/
theorem pressureBetaParticular_unique_of_normalizedPressureResidual
    (a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ b0 bu bv buu buv bvv : ℝ) (hw : w ≠ 0)
    (hM : JetEq 2 (normalizedPressureResidual a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀
      (C b0+(C bu*uPoly+C bv*vPoly)+(C buu*uPoly^2+C buv*uPoly*vPoly+C bvv*vPoly^2))) 0) :
    (C b0+(C bu*uPoly+C bv*vPoly)+(C buu*uPoly^2+C buv*uPoly*vPoly+C bvv*vPoly^2)) =
      pressureBetaParticular a c s p w b0 ((buu+bvv)/2) := by
  let B : DiskPolynomial ℝ :=
    C b0+(C bu*uPoly+C bv*vPoly)+(C buu*uPoly^2+C buv*uPoly*vPoly+C bvv*vPoly^2)
  let P := pressureBetaParticular a c s p w b0 ((buu+bvv)/2)
  obtain ⟨h0,h2⟩ := normalizedPressure_mean_necessary a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀
    b0 bu bv buu buv bvv hM
  have hP : JetEq 2 (normalizedPressureResidual a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ P) 0 :=
    pressure_mde_particular a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ b0 ((buu+bvv)/2) hw h0 h2
  have hDiff : JetEq 2 (C w*angularDerivative (B-P)) 0 := by
    intro i hi
    have h := congrArg (fun q : DiskPolynomial ℝ => q.coeff i) (show
        C w*angularDerivative (B-P) =
          normalizedPressureResidual a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ B -
            normalizedPressureResidual a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ P by
      rw [angularDerivative_subtract, mul_sub]
      simp only [normalizedPressureResidual]
      abel)
    rw [h, coeff_sub, hM i hi, hP i hi, sub_self]
    simp
  let U := -4*a*p/w
  let V := p*(3*a^2-4*c)/w
  let W := (-2*p*s)/w
  have hExpand : B-P = C 0 + (C bu*uPoly+C (bv-U)*vPoly) +
      (C (buu-(buu+bvv)/2+W)*uPoly^2 + C (buv-V)*uPoly*vPoly +
        C (bvv-(buu+bvv)/2-W)*vPoly^2) := by
    have hPform : P = (C b0+C ((buu+bvv)/2)*(uPoly^2+vPoly^2)) +
          (C 0*uPoly+C U*vPoly) +
          (C (-W)*uPoly^2+C V*uPoly*vPoly+C W*vPoly^2) := by
      have hNeg : -W = (2*p*s)/w := by dsimp [W]; ring
      rw [hNeg]
      rfl
    rw [hPform]
    simp only [B, map_add, map_sub, map_zero, map_neg]
    ring
  rw [hExpand] at hDiff
  obtain ⟨hU,hV,hUV,hXY⟩ := zero_quadratic_angular_data _ _ _ _ _ _ _ hw hDiff
  have hX : buu-(buu+bvv)/2+W = 0 := by linarith
  have hY : bvv-(buu+bvv)/2-W = 0 := hXY.trans hX
  change B = P
  apply sub_eq_zero.mp
  rw [hExpand, hU, hV, hUV, hX, hY]
  simp

end

end GarrenBoozer.NearAxis
