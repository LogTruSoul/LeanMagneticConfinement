import GarrenBoozer.NearAxis.FrenetPolynomialRows
import GarrenBoozer.NearAxis.CircularPressure

/-! The axis and linear parts of the raw rows determine the transverse ellipse. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Matrix

noncomputable section

variable {K : Type*} [CommRing K]

private theorem component_one_of_partials (p : DiskPolynomial K) :
    homogeneousComponent 1 p =
      C ((pderiv 0 p).coeff 0) * uPoly + C ((pderiv 1 p).coeff 0) * vPoly := by
  have he := (homogeneousComponent_isHomogeneous 1 p).sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, one_nsmul, ← homogeneousComponent_pderiv, homogeneousComponent_zero] at he
  simpa [mul_comm] using he.symm

private theorem fieldLine_axis_coeff (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (L κ τ : K) (pitch : DiskPolynomial K) :
    (q.fieldLine L κ τ pitch 0).coeff 0 = 0 ∧ (q.fieldLine L κ τ pitch 1).coeff 0 = 0 ∧
      (q.fieldLine L κ τ pitch 2).coeff 0 = L := by
  exact ⟨by simpa using q.fieldLine_coeff_axis hq L κ τ pitch 0,
    by simpa using q.fieldLine_coeff_axis hq L κ τ pitch 1,
    by simpa using q.fieldLine_coeff_axis hq L κ τ pitch 2⟩

theorem rawCovariant_axis_coeff (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (L κ τ : K) (pitch rhs : DiskPolynomial K) (j : Fin 2) :
    (q.rawCovariant L κ τ pitch rhs j).coeff 0 = L * (q.partial j 2).coeff 0 - rhs.coeff 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := fieldLine_axis_coeff q hq L κ τ pitch
  have h₀' : constantCoeff (q.fieldLine L κ τ pitch 0) = 0 := h₀
  have h₁' : constantCoeff (q.fieldLine L κ τ pitch 1) = 0 := h₁
  have h₂' : constantCoeff (q.fieldLine L κ τ pitch 2) = L := h₂
  simp only [← constantCoeff_eq, DiskJetData.rawCovariant, dotProduct, Fin.sum_univ_three, map_sub,
    map_add, map_mul, h₀', h₁', h₂', zero_mul, add_zero, zero_add]

theorem leadingLongitudinal_of_rawRows_of_unit (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (L κ τ : K) (pitch rhsA rhsC : DiskPolynomial K) (hL : IsUnit L)
    (hA₀ : rhsA.coeff 0 = 0) (hC₀ : rhsC.coeff 0 = 0)
    (hA : (q.rawCovariant L κ τ pitch rhsA 0).coeff 0 = 0)
    (hC : (q.rawCovariant L κ τ pitch rhsC 1).coeff 0 = 0) :
    homogeneousComponent 1 (q.shape 2) = 0 := by
  rw [rawCovariant_axis_coeff q hq, hA₀, sub_zero] at hA
  rw [rawCovariant_axis_coeff q hq, hC₀, sub_zero] at hC
  have hu := hL.mul_left_cancel (hA.trans (mul_zero L).symm)
  have hv := hL.mul_left_cancel (hC.trans (mul_zero L).symm)
  rw [component_one_of_partials]
  change (pderiv 0 (q.shape 2)).coeff 0 = 0 at hu
  change (pderiv 1 (q.shape 2)).coeff 0 = 0 at hv
  simp [hu, hv]

theorem leadingLongitudinal_of_rawRows {F : Type*} [Field F] (q : DiskJetData F) (hq : q.VanishesBelow 1)
    (L κ τ : F) (pitch rhsA rhsC : DiskPolynomial F) (hL : L ≠ 0)
    (hA₀ : rhsA.coeff 0 = 0) (hC₀ : rhsC.coeff 0 = 0)
    (hA : (q.rawCovariant L κ τ pitch rhsA 0).coeff 0 = 0)
    (hC : (q.rawCovariant L κ τ pitch rhsC 1).coeff 0 = 0) :
    homogeneousComponent 1 (q.shape 2) = 0 :=
  leadingLongitudinal_of_rawRows_of_unit q hq L κ τ pitch rhsA rhsC
    (isUnit_iff_ne_zero.mpr hL) hA₀ hC₀ hA hC

private theorem vanishesBelow_two_of_component_one_zero {p : DiskPolynomial K}
    (h : VanishesBelow 1 p) (h₁ : homogeneousComponent 1 p = 0) : VanishesBelow 2 p := by
  intro d hd
  by_cases hdeg : d.degree < 1
  · exact h d hdeg
  · have h₁d := congrArg (fun p : DiskPolynomial K ↦ p.coeff d) h₁
    have hdeq : d.degree = 1 := by omega
    simpa [coeff_homogeneousComponent, hdeq] using h₁d

private theorem fieldLineChange_tangent_one (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (L κ τ : K) (pitch : DiskPolynomial K) (hz : homogeneousComponent 1 (q.shape 2) = 0)
    (hzφ : homogeneousComponent 1 (q.toroidal 2) = 0) :
    homogeneousComponent 1 (q.fieldLineChange L κ τ pitch 2) =
      -(C (L * κ) * homogeneousComponent 1 (q.shape 0)) := by
  have hr := vanishesBelow_two_of_component_one_zero (hq 2).1 hz
  have hu : VanishesBelow 1 (uPoly : DiskPolynomial K) :=
    vanishesBelow_of_homogeneous (isHomogeneous_X _ _)
  have hv : VanishesBelow 1 (vPoly : DiskPolynomial K) :=
    vanishesBelow_of_homogeneous (isHomogeneous_X _ _)
  have hAngular := ((hu.mul (hr.pderiv (n := 1) 1)).sub (hv.mul (hr.pderiv (n := 1) 0))).mul_left pitch
  have hZero := hAngular.homogeneousComponent_eq_zero (by decide : 1 < 1 + 1)
  change homogeneousComponent 1 (q.toroidal 2 - C (L * κ) * q.shape 0 +
    pitch * (uPoly * pderiv 1 (q.shape 2) - vPoly * pderiv 0 (q.shape 2))) = _
  rw [map_add, map_sub, hZero, hzφ, homogeneousComponent_C_mul, zero_sub, add_zero]

private theorem fieldLine_metric_one (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (L κ τ : K) (pitch : DiskPolynomial K) :
    homogeneousComponent 1 (q.fieldLine L κ τ pitch ⬝ᵥ q.fieldLine L κ τ pitch) =
      C (2 * L) * homogeneousComponent 1 (q.fieldLineChange L κ τ pitch 2) := by
  let D₀ : ShapeVector K := ![0, 0, C L]
  have h₀ : (D₀ 0).coeff 0 = 0 := by simp [D₀]
  have h₁ : (D₀ 1).coeff 0 = 0 := by simp [D₀]
  have h₂ : (D₀ 2).coeff 0 = L := by simp [D₀]
  have hMetric := metric_shapeUpdate (n := 1) (by decide) D₀ (q.fieldLineChange L κ τ pitch)
    L h₀ h₁ h₂ (hq.fieldLineChange L κ τ pitch)
  have hD : D₀ ⬝ᵥ D₀ = C (L * L) := by simp [D₀, dotProduct, Fin.sum_univ_three]
  have hConst : homogeneousComponent 1 (C (L * L) : DiskPolynomial K) = 0 := by
    apply homogeneousComponent_eq_zero
    simp only [totalDegree_C]
    decide
  rw [map_sub, hD, hConst, sub_zero] at hMetric
  exact hMetric

/-- The first metric row fixes the leading normal coefficient `η/κ`.
`hzφ` expresses toroidal differentiation of the zero longitudinal coefficient. -/
theorem leadingNormal_of_rawMetric_of_inverse (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (L κ τ η Λ : K) (pitch rhs : DiskPolynomial K)
    (hden : 2 * L ^ 2 * κ * Λ = 1)
    (hz : homogeneousComponent 1 (q.shape 2) = 0) (hzφ : homogeneousComponent 1 (q.toroidal 2) = 0)
    (hRhs : homogeneousComponent 1 rhs = -(C (2 * L ^ 2 * η) * uPoly))
    (hS : homogeneousComponent 1 (q.rawMetric L κ τ pitch rhs) = 0) :
    homogeneousComponent 1 (q.shape 0) = C ((2*L^2*η)*Λ) * uPoly := by
  rw [DiskJetData.rawMetric, map_sub, fieldLine_metric_one q hq, fieldLineChange_tangent_one q hq L κ τ pitch hz hzφ,
    hRhs] at hS
  have he : C (2 * L ^ 2 * η) * uPoly - C (2 * L ^ 2 * κ) * homogeneousComponent 1 (q.shape 0) = 0 := by
    simp only [map_mul, map_ofNat, map_pow] at hS ⊢
    linear_combination (norm := ring_nf) hS
  have hx := normalRecurrence_of_inverse _ _ L κ Λ hden he
  rw [mul_comm _ (C Λ), ← mul_assoc, ← map_mul, mul_comm Λ] at hx
  exact hx

theorem leadingNormal_of_rawMetric {F : Type*} [Field F] (q : DiskJetData F) (hq : q.VanishesBelow 1)
    (L κ τ η : F) (pitch rhs : DiskPolynomial F)
    (hden : 2 * L ^ 2 * κ ≠ 0)
    (hz : homogeneousComponent 1 (q.shape 2) = 0) (hzφ : homogeneousComponent 1 (q.toroidal 2) = 0)
    (hRhs : homogeneousComponent 1 rhs = -(C (2 * L ^ 2 * η) * uPoly))
    (hS : homogeneousComponent 1 (q.rawMetric L κ τ pitch rhs) = 0) :
    homogeneousComponent 1 (q.shape 0) = C (η / κ) * uPoly := by
  have hx := leadingNormal_of_rawMetric_of_inverse q hq L κ τ η _ pitch rhs
    (mul_inv_cancel₀ hden) hz hzφ hRhs hS
  have hκ : κ ≠ 0 := by intro hk; exact hden (by simp [hk])
  have hL : L ≠ 0 := by intro h; exact hden (by simp [h])
  have h2 : (2 : F) ≠ 0 := by intro h; exact hden (by simp [h])
  have hs : (2 * L ^ 2 * η) * (2 * L ^ 2 * κ)⁻¹ = η / κ := by
    field_simp [hden, hκ, hL, h2]
  rw [hs] at hx
  exact hx

private theorem toroidalTangent_axis_coeff (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (L κ τ : K) (i : Fin 3) :
    (q.toroidalTangent L κ τ i).coeff 0 = ((![0, 0, C L] : ShapeVector K) i).coeff 0 := by
  have hz := hq.toroidalChange L κ τ i 0 (by simp)
  simp [DiskJetData.toroidalTangent, hz]

theorem rawJacobian_axis_coeff (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (L κ τ : K) (rhs : DiskPolynomial K) :
    (q.rawJacobian L κ τ rhs).coeff 0 =
      ((q.partial 0 0).coeff 0 * (q.partial 1 1).coeff 0 -
        (q.partial 0 1).coeff 0 * (q.partial 1 0).coeff 0) * L - rhs.coeff 0 := by
  have h₀ : constantCoeff (q.toroidalTangent L κ τ 0) = 0 := by
    simpa [constantCoeff_eq] using toroidalTangent_axis_coeff q hq L κ τ 0
  have h₁ : constantCoeff (q.toroidalTangent L κ τ 1) = 0 := by
    simpa [constantCoeff_eq] using toroidalTangent_axis_coeff q hq L κ τ 1
  have h₂ : constantCoeff (q.toroidalTangent L κ τ 2) = L := by
    simpa [constantCoeff_eq] using toroidalTangent_axis_coeff q hq L κ τ 2
  simp [← constantCoeff_eq, DiskJetData.rawJacobian, dotProduct, cross_apply, Fin.sum_univ_three,
    h₀, h₁, h₂]

theorem leadingNormal_axis_partials (q : DiskJetData K) (a : K)
    (hX : homogeneousComponent 1 (q.shape 0) = C a * uPoly) :
    (q.partial 0 0).coeff 0 = a ∧ (q.partial 1 0).coeff 0 = 0 := by
  have hx₀ : homogeneousComponent 0 (q.partial 0 0) = C a := by
    change homogeneousComponent 0 (pderiv 0 (q.shape 0)) = _
    rw [homogeneousComponent_pderiv 0, hX]
    simp [pderiv_X]
  have hx₁ : homogeneousComponent 0 (q.partial 1 0) = C 0 := by
    change homogeneousComponent 0 (pderiv 1 (q.shape 0)) = _
    rw [homogeneousComponent_pderiv 0, hX]
    simp [pderiv_X]
  rw [homogeneousComponent_zero] at hx₀ hx₁
  exact ⟨C_injective (Fin 2) K hx₀, C_injective (Fin 2) K hx₁⟩

/-- The Jacobian condition at the axis fixes the inverse ellipse factor. -/
theorem leadingBinormal_axis_inverse (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (a L κ τ : K) (rhs : DiskPolynomial K) (hL : IsUnit L)
    (hX : homogeneousComponent 1 (q.shape 0) = C a * uPoly)
    (hRhs : rhs.coeff 0 = L) (hJ : (q.rawJacobian L κ τ rhs).coeff 0 = 0) :
    a * (q.partial 1 1).coeff 0 = 1 := by
  obtain ⟨hu, hv⟩ := leadingNormal_axis_partials q a hX
  rw [rawJacobian_axis_coeff q hq, hu, hv, hRhs, mul_zero, sub_zero] at hJ
  exact hL.mul_right_cancel (by simpa using sub_eq_zero.mp hJ)

theorem leadingBinormal_of_rawJacobian_of_inverse (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (a ai L κ τ : K) (rhs : DiskPolynomial K) (hL : IsUnit L) (hai : ai*a = 1)
    (hX : homogeneousComponent 1 (q.shape 0) = C a * uPoly)
    (hRhs : rhs.coeff 0 = L) (hJ : (q.rawJacobian L κ τ rhs).coeff 0 = 0) :
    homogeneousComponent 1 (q.shape 1) = C ((q.partial 0 1).coeff 0) * uPoly + C ai * vPoly := by
  have he := leadingBinormal_axis_inverse q hq a L κ τ rhs hL hX hRhs hJ
  have hc : (q.partial 1 1).coeff 0 = ai := by
    calc
      (q.partial 1 1).coeff 0 = ai*(a*(q.partial 1 1).coeff 0) := by rw [← mul_assoc, hai, one_mul]
      _ = ai := by rw [he, mul_one]
  rw [component_one_of_partials]
  change C ((q.partial 0 1).coeff 0)*uPoly+C ((q.partial 1 1).coeff 0)*vPoly = _
  rw [hc]

/-- The orientation and flux normalization determine the second diagonal
ellipse entry. The free first binormal coefficient is the tilt `σ/a`. -/
theorem leadingBinormal_of_rawJacobian {F : Type*} [Field F] (q : DiskJetData F) (hq : q.VanishesBelow 1)
    (a L κ τ : F) (rhs : DiskPolynomial F) (hL : L ≠ 0)
    (hX : homogeneousComponent 1 (q.shape 0) = C a * uPoly)
    (hRhs : rhs.coeff 0 = L) (hJ : (q.rawJacobian L κ τ rhs).coeff 0 = 0) :
    let σ := a * (q.partial 0 1).coeff 0
    a ≠ 0 ∧ homogeneousComponent 1 (q.shape 1) = C (σ / a) * uPoly + C (1 / a) * vPoly := by
  intro σ
  have hj := leadingBinormal_axis_inverse q hq a L κ τ rhs (isUnit_iff_ne_zero.mpr hL) hX hRhs hJ
  have ha : a ≠ 0 := by intro h; simp [h] at hj
  refine ⟨ha, ?_⟩
  have hc : (q.partial 1 1).coeff 0 = 1 / a := (eq_div_iff ha).mpr (by simpa [mul_comm] using hj)
  have hb : (q.partial 0 1).coeff 0 = σ / a := by
    apply (eq_div_iff ha).mpr
    unfold σ
    ring
  rw [component_one_of_partials]
  change C ((q.partial 0 1).coeff 0) * uPoly + C ((q.partial 1 1).coeff 0) * vPoly = _
  rw [hb, hc]

private theorem angularDerivative_component_one (p : DiskPolynomial K) :
    homogeneousComponent 1 (angularDerivative p) = angularDerivative (homogeneousComponent 1 p) := by
  have hu : (uPoly : DiskPolynomial K).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial K).IsHomogeneous 1 := isHomogeneous_X _ _
  unfold angularDerivative
  rw [map_sub, mul_comm uPoly, mul_comm vPoly, homogeneousComponent_mul_of_homogeneous (n := 0) hu,
    homogeneousComponent_mul_of_homogeneous (n := 0) hv, homogeneousComponent_pderiv, homogeneousComponent_pderiv]
  ring

/-- From the differentiated leading ellipse, the degree-one binormal field
line component is the linear polynomial used in the exact closure theorem. -/
theorem leadingBinormal_fieldLine (q : DiskJetData K) (L κ τ a b c b' c' w : K)
    (pitch : DiskPolynomial K) (hpitch : pitch.coeff 0 = w)
    (hX : homogeneousComponent 1 (q.shape 0) = C a * uPoly)
    (hY : homogeneousComponent 1 (q.shape 1) = C b * uPoly + C c * vPoly)
    (hYφ : homogeneousComponent 1 (q.toroidal 1) = C b' * uPoly + C c' * vPoly) :
    homogeneousComponent 1 (q.fieldLine L κ τ pitch 1) =
      C (b' + L * τ * a + w * c) * uPoly + C (c' - w * b) * vPoly := by
  have hu : VanishesBelow 1 (uPoly : DiskPolynomial K) :=
    vanishesBelow_of_homogeneous (isHomogeneous_X _ _)
  have hv : VanishesBelow 1 (vPoly : DiskPolynomial K) :=
    vanishesBelow_of_homogeneous (isHomogeneous_X _ _)
  have hAngle : VanishesBelow 1 (angularDerivative (q.shape 1)) := by
    unfold angularDerivative
    exact (hu.mul (vanishesBelow_zero (pderiv 1 (q.shape 1)))).sub
      (hv.mul (vanishesBelow_zero (pderiv 0 (q.shape 1))))
  have hAngleComp : homogeneousComponent 1 (pitch * angularDerivative (q.shape 1)) =
      C w * (C c * uPoly - C b * vPoly) := by
    rw [homogeneousComponent_mul_of_order hAngle, hpitch, angularDerivative_component_one, hY,
      angularDerivative_linear]
  have hField : q.fieldLine L κ τ pitch 1 = q.toroidal 1 + C (L * τ) * q.shape 0 +
      pitch * angularDerivative (q.shape 1) := by
    simp only [DiskJetData.fieldLine, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      zero_add, DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial, angularDerivative]
  rw [hField, map_add, map_add, homogeneousComponent_C_mul, hAngleComp, hX, hYφ]
  simp only [map_add, map_sub, map_mul]
  ring

private theorem homogeneousComponent_one_mul (p q : DiskPolynomial K) :
    homogeneousComponent 1 (p * q) =
      C (p.coeff 0) * homogeneousComponent 1 q + C (q.coeff 0) * homogeneousComponent 1 p := by
  have hq : VanishesBelow 1 (q - C (q.coeff 0)) := by
    intro d hd
    have hd₀ : d.degree = 0 := by omega
    obtain rfl := (Finsupp.degree_eq_zero_iff d).mp hd₀
    simp
  have hC : homogeneousComponent 1 (C (q.coeff 0) : DiskPolynomial K) = 0 :=
    homogeneousComponent_eq_zero 1 _ (by rw [totalDegree_C]; decide)
  have h := homogeneousComponent_mul_of_order (p := p) hq
  rw [mul_sub, map_sub, map_sub, hC, sub_zero, mul_comm p (C (q.coeff 0)), homogeneousComponent_C_mul] at h
  linear_combination (norm := ring_nf) h

/-- The metric RHS has its required first transverse term when the first
flux-profile derivative is radial order two and `b₁=ηu`. No analytic expansion
or higher profile regularity is needed for this coefficient. -/
theorem leadingMetricRhs_of_strength (b H T : DiskPolynomial K) (L η : K)
    (hb₀ : b.coeff 0 = 1) (hb₁ : homogeneousComponent 1 b = C η * uPoly)
    (hH₀ : H.coeff 0 = L) (hH₁ : homogeneousComponent 1 H = 0)
    (hEq : JetEq 1 (b ^ 2 * T) (H ^ 2)) :
    homogeneousComponent 1 T = -(C (2 * L ^ 2 * η) * uPoly) := by
  have hb0 : constantCoeff b = 1 := hb₀
  have hH0 : constantCoeff H = L := hH₀
  have hConst := hEq 0 (by simp)
  simp only [← constantCoeff_eq, map_mul, map_pow, hb0, hH0, one_pow, one_mul] at hConst
  have hb_sq0 : (b ^ 2).coeff 0 = 1 := by simp [← constantCoeff_eq, hb0]
  have hb_sq1 : homogeneousComponent 1 (b ^ 2) = C (2 * η) * uPoly := by
    rw [pow_two, homogeneousComponent_one_mul, hb₀, hb₁]
    simp [map_mul, map_ofNat]
    ring
  have h1 : homogeneousComponent 1 (b ^ 2 * T) = homogeneousComponent 1 (H ^ 2) := by
    ext d
    by_cases hd : d.degree = 1
    · simpa [coeff_homogeneousComponent, hd] using hEq d hd.le
    · simp [coeff_homogeneousComponent, hd]
  have hT₀ : T.coeff 0 = L ^ 2 := hConst
  rw [homogeneousComponent_one_mul, hb_sq0, hb_sq1, hT₀, pow_two H,
    homogeneousComponent_one_mul, hH₁] at h1
  simp only [map_one, one_mul, mul_zero, add_zero] at h1
  simp only [map_mul, map_pow, map_ofNat] at h1 ⊢
  linear_combination (norm := ring_nf) h1

end

end GarrenBoozer.NearAxis
