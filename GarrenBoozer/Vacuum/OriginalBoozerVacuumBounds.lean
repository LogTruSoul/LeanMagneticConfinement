import GarrenBoozer.Vacuum.RelabeledVacuumForm
import GarrenBoozer.Vacuum.BoozerBoundWitness

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

/-- The original disk flux divided by its axis field scale. -/
noncomputable def radialDiskFluxShape (w : Transverse) : ℝ := (w 0 ^ 2 + w 1 ^ 2) / 2

private theorem scaled_radialDiskFluxShape (scale : ℝ) :
    (fun p => scale * radialDiskFluxShape (referenceDiskProjection p)) = diskPsi scale := by
  funext p
  simp [radialDiskFluxShape,referenceDiskProjection,diskPsi, mul_div_assoc]

private theorem radialDiskFluxShape_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n radialDiskFluxShape := by
  have h (i : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff (n := n)
  exact ((h 0).pow 2 |>.add ((h 1).pow 2)).div_const 2

private theorem cartesianToroidalReference_scaled (q : Vec3 ℝ) (hq : q 0 ^ 2 + q 1 ^ 2 ≠ 0) :
    (q 0 ^ 2 + q 1 ^ 2) • cartesianToroidalReference q = ![-q 1,q 0,0] := by
  unfold cartesianToroidalReference
  rw [smul_smul,mul_inv_cancel₀ hq,one_smul]

private theorem centeredCylindricalChart_radiusSquared (t : ℝ) (w : Transverse) :
    let q := centeredCylindricalChart (transverseSlice t w)
    q 0 ^ 2 + q 1 ^ 2 = (meridionalRadius w)^2 := by
  simp only [centeredCylindricalChart,transverseSlice_coordinates,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,meridionalRadius]
  change ((1+w 0)*Real.cos t)^2+((1+w 0)*Real.sin t)^2=(1+w 0)^2
  linear_combination (1+w 0)^2 * Real.sin_sq_add_cos_sq t

private theorem transverseSlice_differentiable (p : Transverse × ℝ) :
    DifferentiableAt ℝ (fun a : Transverse × ℝ => transverseSlice a.2 a.1) p := by
  rw [differentiableAt_pi]
  intro i
  fin_cases i <;> simp [transverseSlice_coordinates] <;> fun_prop

/-- Vacuum bounds for a periodic Cartesian Boozer family in its original
transverse disk labels once the relative pitch at the circular reference
has been set to zero. The cylindrical labels used for the resulting
physical RMS are obtained from the actual reference section. -/
theorem vacuum_modeWitness_of_zeroPitch_periodicCartesianBoozer (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {physicalRegion : Set (Vec3 ℝ)}
    {pitch : ℝ × Transverse → ℝ} {T : (ℝ × Transverse) × ℝ → ℝ}
    {G fluxScale : ℝ → ℝ} {beta : ℝ × Transverse → ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hPhys : IsOpen physicalRegion)
    (hMap : ∀ w ∈ s, ∀ t : ℝ, X (0,transverseSlice t w) ∈ physicalRegion)
    (hRadius : ∀ q ∈ physicalRegion, q 0 ^ 2 + q 1 ^ 2 ≠ 0)
    (hAxis : X (0,transverseSlice 0 0) = ![1,0,0])
    (hC : ContDiffAt ℝ 4 (fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)) (0,0))
    (hInv : (fderiv ℝ (fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)) (0,0)).IsInvertible)
    (hJoint : ∀ w ∈ s, ∀ t : ℝ, ContDiffAt ℝ 2 X (0,transverseSlice t w))
    (hVariation : ∀ w ∈ s, ∀ t : ℝ, ContDiffAt ℝ 4 (familyVariation X) (transverseSlice t w))
    (hFieldReg : ContDiffOn ℝ 4 (fun q => B (0,q)) physicalRegion)
    (hB : ∀ q ∈ physicalRegion, ContDiffAt ℝ 2 B (0,q) ∧
      ∀ᶠ δ in 𝓝 0, curl (fun p => B (δ,p)) q = 0 ∧ divergence (fun p => B (δ,p)) q = 0)
    (hBeta : ∀ w ∈ s, ContDiffAt ℝ 2 beta (0,w))
    (hG : DifferentiableAt ℝ G 0) (hScale : DifferentiableAt ℝ fluxScale 0)
    (hCov : ∀ w ∈ s, ∀ t : ℝ, ∀ᶠ δ in 𝓝 0, ∀ v : Vec3 ℝ,
      let a := transverseSlice t w
      B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a v =
        beta (δ,w) * fderiv ℝ (diskPsi (fluxScale δ)) a v + G δ * v 2)
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (hPitch : ∀ w ∈ s, DifferentiableAt ℝ (fun δ => pitch (δ,w)) 0)
    (hPitch0 : ∀ w ∈ s, pitch (0,w) = 0)
    (hT : ∀ w ∈ s, ∀ t, DifferentiableAt ℝ T ((0,w),t))
    (hT0 : ∀ w ∈ s, ∀ t, let q := X (0,transverseSlice t w); T ((0,w),t) = q 0 ^ 2 + q 1 ^ 2)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference physicalRegion)
    (hContra : ∀ w ∈ s, ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      fderiv ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1))
        (w,p.2) (pitch (p.1,w) • poloidalGenerator w,1) =
          T ((p.1,w),p.2) • B (p.1,X (p.1,transverseSlice p.2 w))) :
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ, VacuumBoozerModeWitness m B X relabel phase := by
  have hChart (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      DifferentiableAt ℝ (fun a : Transverse × ℝ => X (0,transverseSlice a.2 a.1)) (w,t) := by
    exact ((hJoint w hw t).differentiableAt (by norm_num)).comp (w,t)
      ((differentiableAt_const (0 : ℝ)).prodMk (transverseSlice_differentiable (w,t)))
  have hToroidal (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      HasDerivAt (fun θ => X (0,transverseSlice θ w))
        ![-X (0,transverseSlice t w) 1,X (0,transverseSlice t w) 0,0] t := by
    have hDir := (hContra w hw t).self_of_nhds
    dsimp only at hDir
    have hValue : B (0,X (0,transverseSlice t w)) = cartesianToroidalReference (X (0,transverseSlice t w)) :=
      hReference (hMap w hw t)
    rw [hPitch0 w hw,zero_smul,hT0 w hw t,hValue,
      cartesianToroidalReference_scaled _ (hRadius _ (hMap w hw t))] at hDir
    have hLift : HasDerivAt (fun θ : ℝ => (w,θ)) ((0 : Transverse),(1 : ℝ)) t := by
      simpa using (hasDerivAt_const t w).prodMk (hasDerivAt_id t)
    have hLine := (hChart w hw t).hasFDerivAt.comp_hasDerivAt t hLift
    change HasDerivAt (fun θ => X (0,transverseSlice θ w)) _ t at hLine
    rwa [hDir] at hLine
  have hRefCov : ∀ᶠ w in 𝓝 (0 : Transverse),
      DifferentiableAt ℝ (fun a => X (0,a)) (transverseSlice 0 w) ∧
      ∀ v : Vec3 ℝ, cartesianToroidalReference (X (0,transverseSlice 0 w)) ⬝ᵥ
        fderiv ℝ (fun a => X (0,a)) (transverseSlice 0 w) v =
          beta (0,w) * fderiv ℝ (diskPsi (fluxScale 0)) (transverseSlice 0 w) v + G 0 * v 2 := by
    filter_upwards [hs.mem_nhds h0s] with w hw
    refine ⟨((hJoint w hw 0).differentiableAt (by norm_num)).comp _
      ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id),?_⟩
    intro v
    have hValue : B (0,X (0,transverseSlice 0 w)) = cartesianToroidalReference (X (0,transverseSlice 0 w)) :=
      hReference (hMap w hw 0)
    simpa only [hValue] using (hCov w hw 0).self_of_nhds v
  have hRegular (w : Transverse) (hw : w ∈ s) (t : ℝ) : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      DifferentiableAt ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1)) (w,p.2) := by
    have hLift : ContinuousAt (fun p : ℝ × ℝ => (p.1,transverseSlice p.2 w)) (0,t) := by
      apply continuousAt_fst.prodMk
      rw [continuousAt_pi]
      intro i
      fin_cases i <;> simp [transverseSlice_coordinates] <;> fun_prop
    filter_upwards [hLift.tendsto.eventually ((hJoint w hw t).eventually (by norm_num))] with p hp
    exact (hp.differentiableAt (by norm_num)).comp (w,p.2)
      ((differentiableAt_const p.1).prodMk (transverseSlice_differentiable (w,p.2)))
  obtain ⟨relabel,phase,s₀,hs₀,h0₀,hMaps,hLabel,hGenerator,hRP,hAligned,hNewContra⟩ :=
    normalize_zeroPitch_periodicCartesianBoozer hs h0s hAxis hC hInv hToroidal hRefCov hRegular hContra
  let Y := spatiallyRelabeledBoozerChart X relabel phase
  let pitch' := fun p : ℝ × Transverse => pitch (p.1,relabel p.2)
  let T' := fun q : (ℝ × Transverse) × ℝ => T ((q.1.1,relabel q.1.2),q.2-phase (relabel q.1.2))
  let generator := relabeledPoloidalGenerator (fun p => X (0,transverseSlice p.2 p.1)) relabel poloidalGenerator
  let s' := s₀ ∩ {w : Transverse | 0 < meridionalRadius w}
  have hs' : IsOpen s' := hs₀.inter (isOpen_lt continuous_const (by unfold meridionalRadius; fun_prop))
  have h0' : (0 : Transverse) ∈ s' := ⟨h0₀,by norm_num [meridionalRadius]⟩
  have hOut (w : Transverse) (hw : w ∈ s') : relabel w ∈ s := hMaps hw.1
  have hRef (w : Transverse) (hw : w ∈ s') (t : ℝ) :
      Y (0,transverseSlice t w) = centeredCylindricalChart (transverseSlice t w) := hAligned w hw.1 t
  have hIn (w : Transverse) (hw : w ∈ s') (t : ℝ) : Y (0,transverseSlice t w) ∈ physicalRegion := by
    simpa only [Y,spatiallyRelabeledBoozerChart,spatialBoozerRelabel_slice] using hMap _ (hOut w hw) (t-phase (relabel w))
  have hForm := UngaugedVacuumFormData.of_reference_relabeling (X := X) (relabel := relabel) (phase := phase)
    (fluxShape := radialDiskFluxShape) hs' hPhys (fun w hw => hRP w hw.1)
    (fun w hw t => by
      simpa only [Y,spatiallyRelabeledBoozerChart,spatialBoozerRelabel_slice] using hRef w hw t)
    (fun w hw => hMap _ (hOut w hw)) (fun w hw => hVariation _ (hOut w hw)) hFieldReg
    (fun w hw => hJoint _ (hOut w hw)) (fun _ _ => radialDiskFluxShape_contDiff.contDiffAt)
    (fun w hw => hBeta _ (hOut w hw)) hG hScale (fun w hw t => by
      simpa only [scaled_radialDiskFluxShape] using hCov _ (hOut w hw) t)
  have hRMS : VacuumModeRMSBounds m B (relabeledGeometricRadius X relabel phase)
      (relabeledGeometricHeight X relabel phase) := by
    refine vacuum_bounds_of_normalized_periodicCartesianBoozer m hm (X := Y) (pitch := pitch') (T := T') hs' h0'
      (fun _ hw => hw.2) hForm generator hGenerator (spatiallyRelabeledBoozerChart_periodic relabel phase hPeriodic)
      (fun w hw => hPitch (relabel w) (hOut w hw)) (fun w hw => hPitch0 (relabel w) (hOut w hw)) ?_ ?_ ?_ ?_ ?_
    · intro w hw t
      apply (hT _ (hOut w hw) (t-phase (relabel w))).comp ((0,w),t)
      have hW : DifferentiableAt ℝ (fun q : (ℝ × Transverse) × ℝ => relabel q.1.2) ((0,w),t) :=
        ((hRP w hw.1).1.differentiableAt (by norm_num)).comp _ (differentiableAt_snd.comp _ differentiableAt_fst)
      have hP : DifferentiableAt ℝ (fun q : (ℝ × Transverse) × ℝ => phase (relabel q.1.2)) ((0,w),t) :=
        ((hRP w hw.1).2.differentiableAt (by norm_num)).comp ((0,w),t) hW
      exact (differentiableAt_fst.comp _ differentiableAt_fst |>.prodMk hW).prodMk (differentiableAt_snd.sub hP)
    · intro w hw t
      have h := hT0 _ (hOut w hw) (t-phase (relabel w))
      change T' ((0,w),t) = _
      rw [show T' ((0,w),t) = _ from h]
      have hX : X (0,transverseSlice (t-phase (relabel w)) (relabel w)) = centeredCylindricalChart (transverseSlice t w) := by
        simpa only [Y,spatiallyRelabeledBoozerChart,spatialBoozerRelabel_slice] using hRef w hw t
      rw [hX]
      exact centeredCylindricalChart_radiusSquared t w
    · intro w hw t
      have hNear : ∀ᶠ q in 𝓝 (Y (0,transverseSlice t w)), q ∈ physicalRegion := hPhys.mem_nhds (hIn w hw t)
      exact hNear.mono hReference
    · intro w hw t
      exact hNewContra w hw.1 t
    · intro w hw t
      rw [← hRef w hw t]
      exact hB _ (hIn w hw t)
  have hNear : ∀ᶠ w in 𝓝 0, w ∈ s' := hs'.mem_nhds h0'
  have hAxisEq (δ t : ℝ) : Y (δ,transverseSlice t 0) = X (δ,transverseSlice t 0) := by
    have hOriginal (u : ℝ) : X (0,transverseSlice u 0) 0 = Real.cos u := by
      have h := pureToroidalReferenceLine_rotation (hToroidal 0 h0s) u
      rw [hAxis] at h
      simpa using congrArg (fun q : Vec3 ℝ => q 0) h
    have hAlign0 := hRef 0 h0' 0
    have hCos : Real.cos (-phase 0) = 1 := by
      have hShift : Y (0,transverseSlice 0 0) = X (0,transverseSlice (-phase 0) 0) := by
        simp only [Y,spatiallyRelabeledBoozerChart,spatialBoozerRelabel_slice,hLabel,zero_sub]
      have h := congrArg (fun q : Vec3 ℝ => q 0) (hShift.symm.trans hAlign0)
      change X (0,transverseSlice (-phase 0) 0) 0 = centeredCylindricalChart (transverseSlice 0 0) 0 at h
      rw [hOriginal] at h
      simpa [transverseSlice_coordinates,centeredCylindricalChart] using h
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp hCos
    have hPeriod := ((hPeriodic (δ,0)).zsmul k) t
    change X (δ,transverseSlice (t+k • (2*Real.pi)) 0) = X (δ,transverseSlice t 0) at hPeriod
    simpa only [Y,spatiallyRelabeledBoozerChart,spatialBoozerRelabel_slice,hLabel,sub_eq_add_neg,
      ← hk,zsmul_eq_mul] using hPeriod
  refine ⟨relabel,phase,⟨hLabel,hAxisEq,(hRP 0 h0₀).1.of_le (by norm_num),?_,?_,?_,?_,hRMS⟩⟩
  · have hPhase := (hRP 0 h0₀).2
    rw [hLabel] at hPhase
    exact hPhase.of_le (by norm_num)
  · filter_upwards [hNear] with w hw t
    have hq := hMap _ (hOut w hw) t
    apply fixedBoozerStrength_contDiffAt (hJoint _ (hOut w hw) t) (hB _ hq).1
    change 0 < B (0,X (0,transverseSlice t (relabel w))) ⬝ᵥ B (0,X (0,transverseSlice t (relabel w)))
    rw [show B (0,X (0,transverseSlice t (relabel w))) =
      cartesianToroidalReference (X (0,transverseSlice t (relabel w))) from hReference hq]
    exact cartesianToroidalReference_strengthSquared_pos _ (hRadius _ hq)
  · apply Eventually.of_forall
    intro w
    apply Eventually.of_forall
    intro δ t
    have hP := hPeriodic (δ,relabel w) t
    change X (δ,transverseSlice (t+2*Real.pi) (relabel w)) = X (δ,transverseSlice t (relabel w)) at hP
    simp only [fixedBoozerStrength,hP]
  · filter_upwards [hNear] with w hw
    have hRefCircle (t : ℝ) : Y (0,transverseSlice t w) = meridionalRadius w • circleRadial t + w 1 • basisPhi := by
      rw [hRef w hw t,transverseSlice_coordinates]
      ext i
      fin_cases i <;> simp [centeredCylindricalChart,meridionalRadius,circleRadial,basisPhi]
    have hJointY (t : ℝ) := hForm.jointRegular _ (hForm.containsSlices w hw t)
    have hY (t : ℝ) : ContDiffAt ℝ 2 (pairedBoozerChart Y) ((0,w),t) := by
      have hSlice : ContDiffAt ℝ 2 (fun p : (ℝ × Transverse) × ℝ => transverseSlice p.2 p.1.2) ((0,w),t) := by
        rw [contDiffAt_pi]
        intro i
        fin_cases i <;> simp [transverseSlice_coordinates] <;> fun_prop
      exact (hJointY t).comp ((0,w),t) ((contDiff_fst.comp contDiff_fst).contDiffAt.prodMk hSlice)
    have hBase (t : ℝ) : B (0,Y (0,transverseSlice t w)) = cartesianToroidalReference (Y (0,transverseSlice t w)) :=
      hReference (hIn w hw t)
    have hPos (t : ℝ) : 0 < B (0,Y (0,transverseSlice t w)) ⬝ᵥ B (0,Y (0,transverseSlice t w)) := by
      rw [hBase t]
      exact cartesianToroidalReference_strengthSquared_pos _ (hRadius _ (hIn w hw t))
    have hStrength (t : ℝ) : fixedBoozerStrength B Y w (0,t) = (meridionalRadius w)⁻¹ := by
      have hPsi : diskPsi 2 (Y (0,transverseSlice t w)) = (meridionalRadius w)^2 := by
        rw [hRef w hw t,diskPsi,show (2 : ℝ) *
          (centeredCylindricalChart (transverseSlice t w) 0 ^ 2 + centeredCylindricalChart (transverseSlice t w) 1 ^ 2) / 2 =
          centeredCylindricalChart (transverseSlice t w) 0 ^ 2 + centeredCylindricalChart (transverseSlice t w) 1 ^ 2 from by ring]
        exact centeredCylindricalChart_radiusSquared t w
      have hNZ : diskPsi 2 (Y (0,transverseSlice t w)) ≠ 0 := by rw [hPsi]; exact pow_ne_zero 2 hw.2.ne'
      change Real.sqrt (B (0,Y (0,transverseSlice t w)) ⬝ᵥ B (0,Y (0,transverseSlice t w))) = _
      have hr0 : 0 ≤ meridionalRadius w := hw.2.le
      rw [hBase t,cartesianToroidalReference_measured_strength _ hNZ,hPsi,Real.sqrt_sq hr0]
    exact chartStrengthMode_eq_fixedBoozerStrengthMode m hw.2 hY
      (spatiallyRelabeledBoozerChart_periodic relabel phase hPeriodic) hRefCircle
      (fun t => (fixedBoozerStrength_contDiffAt (hJointY t) (hB _ (hIn w hw t)).1 (hPos t)).differentiableAt (by norm_num))
      (fun s t => (hStrength s).trans (hStrength t).symm)


/-- Projection to the three RMS bounds in the original API. -/
theorem vacuum_bounds_of_zeroPitch_periodicCartesianBoozer (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {physicalRegion : Set (Vec3 ℝ)}
    {pitch : ℝ × Transverse → ℝ} {T : (ℝ × Transverse) × ℝ → ℝ}
    {G fluxScale : ℝ → ℝ} {beta : ℝ × Transverse → ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hPhys : IsOpen physicalRegion)
    (hMap : ∀ w ∈ s, ∀ t : ℝ, X (0,transverseSlice t w) ∈ physicalRegion)
    (hRadius : ∀ q ∈ physicalRegion, q 0 ^ 2 + q 1 ^ 2 ≠ 0)
    (hAxis : X (0,transverseSlice 0 0) = ![1,0,0])
    (hC : ContDiffAt ℝ 4 (fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)) (0,0))
    (hInv : (fderiv ℝ (fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)) (0,0)).IsInvertible)
    (hJoint : ∀ w ∈ s, ∀ t : ℝ, ContDiffAt ℝ 2 X (0,transverseSlice t w))
    (hVariation : ∀ w ∈ s, ∀ t : ℝ, ContDiffAt ℝ 4 (familyVariation X) (transverseSlice t w))
    (hFieldReg : ContDiffOn ℝ 4 (fun q => B (0,q)) physicalRegion)
    (hB : ∀ q ∈ physicalRegion, ContDiffAt ℝ 2 B (0,q) ∧
      ∀ᶠ δ in 𝓝 0, curl (fun p => B (δ,p)) q = 0 ∧ divergence (fun p => B (δ,p)) q = 0)
    (hBeta : ∀ w ∈ s, ContDiffAt ℝ 2 beta (0,w))
    (hG : DifferentiableAt ℝ G 0) (hScale : DifferentiableAt ℝ fluxScale 0)
    (hCov : ∀ w ∈ s, ∀ t : ℝ, ∀ᶠ δ in 𝓝 0, ∀ v : Vec3 ℝ,
      let a := transverseSlice t w
      B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a v =
        beta (δ,w) * fderiv ℝ (diskPsi (fluxScale δ)) a v + G δ * v 2)
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (hPitch : ∀ w ∈ s, DifferentiableAt ℝ (fun δ => pitch (δ,w)) 0)
    (hPitch0 : ∀ w ∈ s, pitch (0,w) = 0)
    (hT : ∀ w ∈ s, ∀ t, DifferentiableAt ℝ T ((0,w),t))
    (hT0 : ∀ w ∈ s, ∀ t, let q := X (0,transverseSlice t w); T ((0,w),t) = q 0 ^ 2 + q 1 ^ 2)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference physicalRegion)
    (hContra : ∀ w ∈ s, ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      fderiv ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1))
        (w,p.2) (pitch (p.1,w) • poloidalGenerator w,1) =
          T ((p.1,w),p.2) • B (p.1,X (p.1,transverseSlice p.2 w))) :
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ,
    let Y := spatiallyRelabeledBoozerChart X relabel phase
    let R := fun (w : Transverse) (p : ℝ × ℝ) => geometricChartRadius (pairedBoozerChart Y) ((p.1,w),p.2)
    let Z := fun (w : Transverse) (p : ℝ × ℝ) => geometricChartHeight (pairedBoozerChart Y) ((p.1,w),p.2)
    let P := complexDiskTaylor (chartStrengthMode m B R Z) 3
    diskCoeff P 0 0 = 0 → diskCoeff P 1 0 = 0 → diskCoeff P 0 1 = 0 →
    let x := (m : ℝ)^2
    let F := geometricAngularMode m (familyVariation (R 0))
    let Gm := geometricAngularMode m (familyVariation (Z 0))
    let g := diskStrengthJet P
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖Gm‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x F Gm ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) := by
  obtain ⟨relabel,phase,h⟩ := vacuum_modeWitness_of_zeroPitch_periodicCartesianBoozer m hm hs h0s hPhys hMap hRadius hAxis hC hInv hJoint hVariation hFieldReg hB hBeta hG hScale hCov hPeriodic hPitch hPitch0 hT hT0 hReference hContra
  exact ⟨relabel,phase,h.bounds⟩

end GarrenBoozer.Vacuum
