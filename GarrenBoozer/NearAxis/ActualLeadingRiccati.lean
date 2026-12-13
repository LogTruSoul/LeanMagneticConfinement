import GarrenBoozer.NearAxis.LeadingRiccati
import GarrenBoozer.NearAxis.LeadingEllipse
import GarrenBoozer.NearAxis.ClosedCovariantRows
import GarrenBoozer.NearAxis.FrenetOffsetTaylor

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Filter Matrix
open scoped Topology

noncomputable section

/-- An actual linear transverse Taylor polynomial can be differentiated
coefficientwise in the real toroidal angle. -/
private theorem actualLeadingToroidal_of_linearTaylor
    {f : Fin 3 → Vec3 ℝ → ℝ} {θ : ℝ} {a b : ℝ → ℝ} {a' b' : ℝ} (i : Fin 3)
    (hCoeff : ∀ d : Fin 2 →₀ ℕ,
      HasDerivAt (fun t => (diskTaylor (meridionalOffsets f t i) 3).coeff d)
        ((diskTaylor (meridionalOffsetsToroidal f θ i) 3).coeff d) θ)
    (ha : HasDerivAt a a' θ) (hb : HasDerivAt b b' θ)
    (hFit : ∀ᶠ t in 𝓝 θ, homogeneousComponent 1 ((actualDiskJetData f t).shape i) =
      C (a t)*uPoly+C (b t)*vPoly) :
    homogeneousComponent 1 ((actualDiskJetData f θ).toroidal i) =
      C a'*uPoly+C b'*vPoly := by
  have hU (v : ℝ) : (C v*uPoly : DiskPolynomial ℝ).IsHomogeneous 1 :=
    (isHomogeneous_X (R := ℝ) (0 : Fin 2)).C_mul v
  have hV (v : ℝ) : (C v*vPoly : DiskPolynomial ℝ).IsHomogeneous 1 :=
    (isHomogeneous_X (R := ℝ) (1 : Fin 2)).C_mul v
  ext d
  by_cases hd : d.degree = 1
  · have hGerm : (fun t => (diskTaylor (meridionalOffsets f t i) 3).coeff d) =ᶠ[𝓝 θ]
        fun t => a t*(uPoly : DiskPolynomial ℝ).coeff d+b t*(vPoly : DiskPolynomial ℝ).coeff d := by
      filter_upwards [hFit] with t ht
      have h := congrArg (fun p : DiskPolynomial ℝ => p.coeff d) ht
      rw [coeff_homogeneousComponent,ite_eq_left hd] at h
      rw [← truncate_diskTaylor _ (by decide : 3 ≤ 4),coeff_truncate,ite_eq_left (by omega : d.degree ≤ 3)]
      simpa [actualDiskJetData,coeff_C_mul] using h
    have hDeriv := (ha.mul_const ((uPoly : DiskPolynomial ℝ).coeff d)).add
      (hb.mul_const ((vPoly : DiskPolynomial ℝ).coeff d))
    rw [coeff_homogeneousComponent,ite_eq_left hd]
    simpa [actualDiskJetData,coeff_C_mul] using (hCoeff d).unique (hDeriv.congr_of_eventuallyEq hGerm)
  · rw [coeff_homogeneousComponent,ite_eq_right hd,((hU _).add (hV _)).coeff_eq_zero hd]

private theorem leadingDifference_vanishesBelow {p r : DiskPolynomial ℝ}
    (hp : VanishesBelow 1 p) (hr : VanishesBelow 1 r)
    (hOne : homogeneousComponent 1 p = homogeneousComponent 1 r) : VanishesBelow 2 (p-r) := by
  intro d hd
  by_cases h₁ : d.degree = 1
  · have h := congrArg (fun q : DiskPolynomial ℝ => q.coeff d) hOne
    simpa only [coeff_sub,sub_eq_zero,coeff_homogeneousComponent,ite_eq_left h₁] using h
  · rw [coeff_sub,hp d (by omega),hr d (by omega),sub_zero]

/-- The actual leading ellipse and the first two covariant rows imply
the Riccati relation with the genuine derivative of the tilt. The
degree-one toroidal rows follow from the spatial derivatives of the
original offsets. -/
theorem actualLeadingRiccati_of_rawCovariantRows
    {chart : Vec3 ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ} {θ : ℝ} {a c σ : ℝ → ℝ}
    (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hFrame : ∀ t, ∀ j, DifferentiableAt ℝ (fun z => frame z j) t)
    (ha : DifferentiableAt ℝ a θ) (hc : DifferentiableAt ℝ c θ) (hσ : DifferentiableAt ℝ σ θ)
    (hInv : a θ*c θ = 1)
    (hEllipse : let f := physicalFrameOffsets chart (diskAxisCurve chart) frame
      ∀ᶠ t in 𝓝 θ, ∀ i : Fin 3,
      homogeneousComponent 1 ((actualDiskJetData f t).shape i) =
        (leadingPlanarEllipse (a t) (σ t*c t) (c t) 0 0 0).shape i)
    (w L κ τ β I₂ T₀ : ℝ) (p rhsA rhsC : DiskPolynomial ℝ) (hP : p.coeff 0 = w)
    (hRhsA : homogeneousComponent 1 rhsA = C T₀*(C β*uPoly-C I₂*vPoly))
    (hRhsC : homogeneousComponent 1 rhsC = C T₀*(C β*vPoly+C I₂*uPoly))
    (hRows : let q := actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame) θ
      homogeneousComponent 1 (q.rawCovariant L κ τ p rhsA 0) = 0 ∧
      homogeneousComponent 1 (q.rawCovariant L κ τ p rhsC 1) = 0) :
    deriv σ θ+w*(1+(σ θ)^2+(a θ)^4)-2*(a θ)^2*(T₀*I₂-L*τ) = 0 := by
  let f := physicalFrameOffsets chart (diskAxisCurve chart) frame
  let q := actualDiskJetData f θ
  have hOrder : q.VanishesBelow 1 := diskAxisJetData_vanishesBelow frame θ
    ((hChart θ).differentiableAt (by norm_num)) (hFrame θ)
  let e := leadingPlanarEllipse (a θ) (σ θ*c θ) (c θ) (deriv a θ)
    (deriv σ θ*c θ+σ θ*deriv c θ) (deriv c θ)
  have he := leadingPlanarEllipse_order (a θ) (σ θ*c θ) (c θ) (deriv a θ)
    (deriv σ θ*c θ+σ θ*deriv c θ) (deriv c θ)
  have hU (z : ℝ) : homogeneousComponent 1 (C z*uPoly : DiskPolynomial ℝ) = C z*uPoly :=
    homogeneousComponent_eq_self ((isHomogeneous_X (R := ℝ) (0 : Fin 2)).C_mul z)
  have hV (z : ℝ) : homogeneousComponent 1 (C z*vPoly : DiskPolynomial ℝ) = C z*vPoly :=
    homogeneousComponent_eq_self ((isHomogeneous_X (R := ℝ) (1 : Fin 2)).C_mul z)
  have hShape (i : Fin 3) : homogeneousComponent 1 (q.shape i) = homogeneousComponent 1 (e.shape i) := by
    rw [hEllipse.self_of_nhds i]
    fin_cases i
    · exact (hU _).symm
    · change C (σ θ*c θ)*uPoly+C (c θ)*vPoly =
        homogeneousComponent 1 (C (σ θ*c θ)*uPoly+C (c θ)*vPoly)
      rw [map_add,hU,hV]
    · exact (map_zero (homogeneousComponent 1)).symm
  have hCoeff (i : Fin 3) (d : Fin 2 →₀ ℕ) :
      HasDerivAt (fun t => (diskTaylor (meridionalOffsets f t i) 3).coeff d)
        ((diskTaylor (meridionalOffsetsToroidal f θ i) 3).coeff d) θ :=
    hasDerivAt_FrenetOffsetTaylor_coeff i 3 le_rfl hChart hFrame d
  have hTor₀ := actualLeadingToroidal_of_linearTaylor 0 (hCoeff 0) ha.hasDerivAt
    (hasDerivAt_const θ (0 : ℝ)) (hEllipse.mono fun t h => by
      simpa [leadingPlanarEllipse] using h 0)
  have hTor₁ := actualLeadingToroidal_of_linearTaylor 1 (hCoeff 1) (hσ.hasDerivAt.mul hc.hasDerivAt)
    hc.hasDerivAt (hEllipse.mono fun t h => by
      simpa [leadingPlanarEllipse] using h 1)
  have hTor₂ := actualLeadingToroidal_of_linearTaylor 2 (hCoeff 2) (hasDerivAt_const θ (0 : ℝ))
    (hasDerivAt_const θ (0 : ℝ)) (hEllipse.mono fun t h => by
      simpa [leadingPlanarEllipse] using h 2)
  have hTor (i : Fin 3) : homogeneousComponent 1 (q.toroidal i) = homogeneousComponent 1 (e.toroidal i) := by
    fin_cases i
    · simpa [q,e,leadingPlanarEllipse,hU] using hTor₀
    · change homogeneousComponent 1 ((actualDiskJetData f θ).toroidal 1) =
        homogeneousComponent 1 (C (deriv σ θ*c θ+σ θ*deriv c θ)*uPoly+C (deriv c θ)*vPoly)
      rw [map_add,hU,hV]
      exact hTor₁
    · simpa [q,e,leadingPlanarEllipse] using hTor₂
  let r : DiskJetData ℝ := ⟨q.shape-e.shape,q.toroidal-e.toroidal⟩
  have hr : r.VanishesBelow 2 := fun i =>
    ⟨leadingDifference_vanishesBelow (hOrder i).1 (he i).1 (hShape i),
      leadingDifference_vanishesBelow (hOrder i).2 (he i).2 (hTor i)⟩
  have hq : e+r = q := by
    have hshape : e.shape+(q.shape-e.shape) = q.shape := by abel
    have htor : e.toroidal+(q.toroidal-e.toroidal) = q.toroidal := by abel
    exact congrArg₂ DiskJetData.mk hshape htor
  apply leadingRiccati_of_rawCovariants (a θ) (c θ) (deriv a θ) (deriv c θ) (σ θ) (deriv σ θ)
    w L κ τ β I₂ T₀ r hr hInv p rhsA rhsC hP hRhsA hRhsC
  change homogeneousComponent 1 ((e+r).rawCovariant L κ τ p rhsA 0) = 0 ∧
    homogeneousComponent 1 ((e+r).rawCovariant L κ τ p rhsC 1) = 0
  simpa only [hq] using hRows

/-- The actual four low-order geometric rows recover the leading ellipse
and the Riccati equation. The scalar inputs are the constant and linear
parts of the geometric targets, and the genuine derivatives are taken
in the original toroidal angle. -/
theorem actualLeadingRiccati_of_rawRows
    {chart : Vec3 ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ} {θ : ℝ}
    {L κ τ : ℝ → ℝ} {pitch rhsJ rhsS rhsA rhsC : ℝ → DiskPolynomial ℝ}
    (η w β I₂ T₀ : ℝ)
    (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hFrame : ∀ t, ∀ i : Fin 3, DifferentiableAt ℝ (fun z => frame z i) t)
    (hL : ∀ t, L t ≠ 0) (hκ : ∀ t, κ t ≠ 0) (hκDeriv : DifferentiableAt ℝ κ θ)
    (hTargets : ∀ t, (rhsA t).coeff 0 = 0 ∧ (rhsC t).coeff 0 = 0 ∧
      (rhsJ t).coeff 0 = L t ∧ homogeneousComponent 1 (rhsS t) = -(C (2*(L t)^2*η)*uPoly))
    (hP : (pitch θ).coeff 0 = w)
    (hRhsA : homogeneousComponent 1 (rhsA θ) = C T₀*(C β*uPoly-C I₂*vPoly))
    (hRhsC : homogeneousComponent 1 (rhsC θ) = C T₀*(C β*vPoly+C I₂*uPoly))
    (hRows : let f := physicalFrameOffsets chart (diskAxisCurve chart) frame
      ∀ t, let q := actualDiskJetData f t
        JetEq 2 (q.rawJacobian (L t) (κ t) (τ t) (rhsJ t)) 0 ∧
        JetEq 3 (q.rawMetric (L t) (κ t) (τ t) (pitch t) (rhsS t)) 0 ∧
        JetEq 3 (q.rawCovariant (L t) (κ t) (τ t) (pitch t) (rhsA t) 0) 0 ∧
        JetEq 3 (q.rawCovariant (L t) (κ t) (τ t) (pitch t) (rhsC t) 1) 0) :
    let f := physicalFrameOffsets chart (diskAxisCurve chart) frame
    let a := fun t => η/κ t
    let σ := fun t => a t*((actualDiskJetData f t).partial 0 1).coeff 0
    deriv σ θ+w*(1+(σ θ)^2+(a θ)^4)-2*(a θ)^2*(T₀*I₂-L θ*τ θ) = 0 := by
  intro f a σ
  let q t := actualDiskJetData f t
  let c t := (a t)⁻¹
  have hOrder (t : ℝ) : (q t).VanishesBelow 1 := diskAxisJetData_vanishesBelow frame t
    ((hChart t).differentiableAt (by norm_num)) (hFrame t)
  have hZ (t : ℝ) : homogeneousComponent 1 ((q t).shape 2) = 0 := by
    obtain ⟨hA₀,hC₀,_,_⟩ := hTargets t
    obtain ⟨_,_,hA,hC⟩ := hRows t
    exact leadingLongitudinal_of_rawRows (q t) (hOrder t) (L t) (κ t) (τ t)
      (pitch t) (rhsA t) (rhsC t) (hL t) hA₀ hC₀
      (by simpa using hA 0 (by simp))
      (by simpa using hC 0 (by simp))
  have hTorZ (t : ℝ) : homogeneousComponent 1 ((q t).toroidal 2) = 0 := by
    have h := actualLeadingToroidal_of_linearTaylor (f := f) 2
      (hasDerivAt_FrenetOffsetTaylor_coeff (φ := t) 2 3 le_rfl hChart hFrame)
      (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (0 : ℝ))
      (Eventually.of_forall fun z => by simpa using hZ z)
    simpa using h
  have hX (t : ℝ) : homogeneousComponent 1 ((q t).shape 0) = C (a t)*uPoly := by
    exact leadingNormal_of_rawMetric (q t) (hOrder t) (L t) (κ t) (τ t) η
      (pitch t) (rhsS t) (by exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hL t))) (hκ t))
      (hZ t) (hTorZ t) (hTargets t).2.2.2
      (by simpa only [map_zero] using (hRows t).2.1.homogeneous_eq (by decide : 1 ≤ 3))
  have hY (t : ℝ) : a t ≠ 0 ∧ homogeneousComponent 1 ((q t).shape 1) =
      C (σ t/a t)*uPoly+C (1/a t)*vPoly :=
    leadingBinormal_of_rawJacobian (q t) (hOrder t) (a t) (L t) (κ t) (τ t)
      (rhsJ t) (hL t) (hX t) (hTargets t).2.2.1 (by simpa using (hRows t).1 0 (by simp))
  have ha : DifferentiableAt ℝ a θ := by
    simpa only [a,div_eq_mul_inv,Pi.inv_apply] using (hκDeriv.inv (hκ θ)).const_mul η
  have hc : DifferentiableAt ℝ c θ := ha.inv (hY θ).1
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1
  have hd : d.degree = 1 := by simp [d,Finsupp.degree_single]
  have hB (t : ℝ) : ((q t).partial 0 1).coeff 0 = (diskTaylor (meridionalOffsets f t 1) 3).coeff d := by
    change (pderiv 0 (diskTaylor (meridionalOffsets f t 1) 4)).coeff 0 = _
    simp only [coeff_pderiv,zero_add,Finsupp.zero_apply,Nat.cast_zero,mul_one]
    rw [← truncate_diskTaylor _ (by decide : 3 ≤ 4),coeff_truncate,ite_eq_left (by omega : d.degree ≤ 3)]
  have hσ : DifferentiableAt ℝ σ θ := by
    change DifferentiableAt ℝ (fun t => a t*((q t).partial 0 1).coeff 0) θ
    simp_rw [hB]
    exact ha.mul (hasDerivAt_FrenetOffsetTaylor_coeff (φ := θ) 1 3 le_rfl hChart hFrame d).differentiableAt
  have hEllipse (t : ℝ) (i : Fin 3) : homogeneousComponent 1 ((q t).shape i) =
      (leadingPlanarEllipse (a t) (σ t*c t) (c t) 0 0 0).shape i := by
    fin_cases i
    · exact hX t
    · change homogeneousComponent 1 ((q t).shape 1) = C (σ t*c t)*uPoly+C (c t)*vPoly
      simpa only [div_eq_mul_inv,one_mul,c] using (hY t).2
    · exact hZ t
  apply actualLeadingRiccati_of_rawCovariantRows hChart hFrame ha hc hσ
    (mul_inv_cancel₀ (hY θ).1) (Eventually.of_forall hEllipse)
    w (L θ) (κ θ) (τ θ) β I₂ T₀ (pitch θ) (rhsA θ) (rhsC θ) hP hRhsA hRhsC
  exact ⟨by simpa only [map_zero] using (hRows θ).2.2.1.homogeneous_eq (by decide : 1 ≤ 3),
    by simpa only [map_zero] using (hRows θ).2.2.2.homogeneous_eq (by decide : 1 ≤ 3)⟩

end
end GarrenBoozer.NearAxis
