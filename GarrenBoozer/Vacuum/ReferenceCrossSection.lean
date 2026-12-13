import GarrenBoozer.Vacuum.BoozerPitchProjection

open Filter Topology

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

/-- A nonsingular Cartesian reference chart with a valid geometric angular
coordinate can use `(R-1,Z)` as transverse labels on a fixed-angle section.
This finite-order relabeling is provided by the local inverse theorem. -/
theorem local_referenceCrossSection_relabeling
    {chart : Transverse × ℝ → Vec3 ℝ} {R Z angle : Transverse × ℝ → ℝ} {a : Transverse × ℝ}
    (hChart : DifferentiableAt ℝ chart a) (hInv : (fderiv ℝ chart a).IsInvertible)
    (hAngle : DifferentiableAt ℝ angle a) (hAngular : fderiv ℝ angle a (0,1) ≠ 0)
    (hR : ContDiffAt ℝ 4 R (a.1,angle a)) (hZ : ContDiffAt ℝ 4 Z (a.1,angle a))
    (hPosition : chart =ᶠ[𝓝 a] fun p => R (p.1,angle p) • circleRadial (angle p) +
      Z (p.1,angle p) • basisPhi) :
    let sectionMap : Transverse → Transverse := fun w => ![R (w,angle a)-1,Z (w,angle a)]
    ∃ relabel : Transverse → Transverse,
      relabel (sectionMap a.1) = a.1 ∧ ContDiffAt ℝ 4 relabel (sectionMap a.1) ∧
      (∀ᶠ w in 𝓝 (sectionMap a.1), sectionMap (relabel w) = w) ∧
      ∀ᶠ w in 𝓝 a.1, relabel (sectionMap w) = w := by
  let t := angle a
  let sectionMap : Transverse → Transverse := fun w => ![R (w,t)-1,Z (w,t)]
  let I := ContinuousLinearMap.inl ℝ Transverse ℝ
  let rDeriv := (fderiv ℝ R (a.1,t)).comp I
  let zDeriv := (fderiv ℝ Z (a.1,t)).comp I
  let K : Transverse →L[ℝ] Transverse := ContinuousLinearMap.pi ![rDeriv,zDeriv]
  have hSlice' : ContDiff ℝ 4 (fun w : Transverse => (w,t)) := by fun_prop
  have hSmooth : ContDiffAt ℝ 4 sectionMap a.1 := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · change ContDiffAt ℝ 4 (fun w : Transverse => R (w,t) - 1) a.1
      apply ContDiffAt.sub
      · exact hR.comp a.1 hSlice'.contDiffAt
      · exact contDiffAt_const
    · change ContDiffAt ℝ 4 (fun w : Transverse => Z (w,t)) a.1
      exact hZ.comp a.1 hSlice'.contDiffAt
  have hSlice : HasFDerivAt (fun w : Transverse => (w,t)) I a.1 := by
    have he : (fun w : Transverse => (w,t)) = fun w => I w + (0,t) := by funext w; simp [I]
    rw [he]
    exact I.hasFDerivAt.add_const (0,t)
  have hK : HasFDerivAt sectionMap K a.1 := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (((hR.differentiableAt (by norm_num)).hasFDerivAt.comp a.1 hSlice).sub_const 1)
    · exact (hZ.differentiableAt (by norm_num)).hasFDerivAt.comp a.1 hSlice
  have hKZero : ∀ w, K w = 0 → w = 0 := by
    intro w hw
    let A := fderiv ℝ angle a
    let ξ : Transverse × ℝ := (w,-A (w,0) / A (0,1))
    have hSlope : A (0,1) ≠ 0 := hAngular
    have hZero : A ξ = 0 := by
      have he : ξ = (w,0) + (-A (w,0) / A (0,1)) • ((0 : Transverse),(1 : ℝ)) := by
        simp [ξ]
      rw [he,map_add,map_smul,smul_eq_mul]
      field_simp
      ring
    have hR0 : fderiv ℝ R (a.1,t) (w,0) = 0 := congrArg (fun p : Transverse => p 0) hw
    have hZ0 : fderiv ℝ Z (a.1,t) (w,0) = 0 := congrArg (fun p : Transverse => p 1) hw
    have h := fderiv_geometricChart_coordinates (ξ := ξ) hChart hAngle
      (hR.differentiableAt (by norm_num)) (hZ.differentiableAt (by norm_num)) hPosition
    change fderiv ℝ chart a ξ = R (a.1,t) • ((A ξ) • circleTangent t) +
      fderiv ℝ R (a.1,t) (w,A ξ) • circleRadial t +
      fderiv ℝ Z (a.1,t) (w,A ξ) • basisPhi at h
    rw [hZero,hR0,hZ0] at h
    simp only [zero_smul,smul_zero,add_zero] at h
    obtain ⟨e,he⟩ := hInv
    have he' : e ξ = fderiv ℝ chart a ξ :=
      congrArg (fun L : Transverse × ℝ →L[ℝ] Vec3 ℝ => L ξ) he
    have hz : e ξ = e 0 := by rw [he',e.map_zero]; exact h
    exact congrArg Prod.fst (e.injective hz)
  have hKInj : Function.Injective K := fun x y h =>
    sub_eq_zero.mp (hKZero (x-y) (by rw [map_sub,h,sub_self]))
  have hKSurj : Function.Surjective K := LinearMap.injective_iff_surjective.mp hKInj
  let equiv := (LinearEquiv.ofBijective K.toLinearMap ⟨hKInj,hKSurj⟩).toContinuousLinearEquiv
  have hDeriv : HasFDerivAt sectionMap equiv.toContinuousLinearMap a.1 := hK
  have hn : (4 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hStrict := hSmooth.hasStrictFDerivAt hDeriv hn
  exact ⟨hSmooth.localInverse hDeriv hn,hSmooth.localInverse_apply_image hDeriv hn,
    hSmooth.to_localInverse hDeriv hn,hStrict.eventually_right_inverse,hStrict.eventually_left_inverse⟩

end GarrenBoozer.Vacuum
