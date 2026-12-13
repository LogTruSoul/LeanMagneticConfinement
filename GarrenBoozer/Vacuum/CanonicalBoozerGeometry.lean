import GarrenBoozer.Vacuum.ExactBoozerFamilyBounds
import GarrenBoozer.Vacuum.PeriodicCartesianChart
import GarrenBoozer.Vacuum.ToroidalReferencePitch

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

/-- The actual Cartesian family with the parameter and transverse labels
grouped separately from the toroidal lift. -/
def pairedBoozerChart (X : ℝ × Vec3 ℝ → Vec3 ℝ) (p : (ℝ × Transverse) × ℝ) : Vec3 ℝ :=
  X (p.1.1,transverseSlice p.2 p.1.2)

theorem cartesianToroidalReference_circular {R Z : ℝ × ℝ → ℝ} {δ t : ℝ}
    (hr : R (δ,t) ≠ 0) : cartesianToroidalReference (circularLinePosition R Z δ t) =
    (R (δ,t))⁻¹ • circleTangent t := by
  let r := R (δ,t)
  let q := circularLinePosition R Z δ t
  have hx : q 0 = r * Real.cos t := by simp [q,circularLinePosition,circleRadial,basisPhi,r,smul_eq_mul]
  have hy : q 1 = r * Real.sin t := by simp [q,circularLinePosition,circleRadial,basisPhi,r,smul_eq_mul]
  have hSq : q 0 ^ 2 + q 1 ^ 2 = r^2 := by
    rw [hx,hy]
    linear_combination r^2 * Real.sin_sq_add_cos_sq t
  change (q 0^2+q 1^2)⁻¹ • ![-q 1,q 0,0] = r⁻¹ • circleTangent t
  rw [hSq,hx,hy]
  have he : (![-(r*Real.sin t),r*Real.cos t,0] : Vec3 ℝ) = r • circleTangent t := by
    ext i
    fin_cases i <;> simp [circleTangent,smul_eq_mul]
  rw [he,smul_smul,show (r^2)⁻¹*r = r⁻¹ from by field_simp [show r ≠ 0 from hr]]

/-- Construct the geometric-angle Boozer data from one periodic Cartesian
family and its exact original contravariant direction. Both meridional
coordinates are the same explicitly defined functions for all labels. -/
theorem PeriodicBoozerGeometryAt.of_periodic_cartesian
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {T : (ℝ × Transverse) × ℝ → ℝ}
    {pitch : ℝ × Transverse → ℝ} {s : Set Transverse} (hs : IsOpen s)
    {w v : Transverse} (hw : w ∈ s) {pitchVariation : ℝ}
    (hRadius : 0 < meridionalRadius w)
    (hRegular : ∀ t, ContDiffAt ℝ 2 (pairedBoozerChart X) ((0,w),t))
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (hAligned : ∀ a ∈ s, ∀ t, X (0,transverseSlice t a) =
      meridionalRadius a • circleRadial t + a 1 • basisPhi)
    (hRegularAll : ∀ a ∈ s, ∀ t, ContDiffAt ℝ 2 (pairedBoozerChart X) ((0,a),t))
    (hRadiusAll : ∀ a ∈ s, 0 < meridionalRadius a)
    (hPitch : HasDerivAt (fun δ => pitch (δ,w)) pitchVariation 0) (hPitch0 : pitch (0,w) = 0)
    (hT : ∀ t, DifferentiableAt ℝ T ((0,w),t)) (hT0 : ∀ t, T ((0,w),t) = (meridionalRadius w)^2)
    (hReferenceField : ∀ t, (fun q => B (0,q)) =ᶠ[𝓝 (X (0,transverseSlice t w))]
      cartesianToroidalReference)
    (hContra : ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      fderiv ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1))
        (w,p.2) (pitch (p.1,w) • v,1) =
          T ((p.1,w),p.2) • B (p.1,pairedBoozerChart X ((p.1,w),p.2))) :
    let chart := pairedBoozerChart X
    let ρ := fun p : ℝ × (Transverse × ℝ) => geometricChartRadius chart ((p.1,p.2.1),p.2.2)
    let ζ := fun p : ℝ × (Transverse × ℝ) => geometricChartHeight chart ((p.1,p.2.1),p.2.2)
    let angle := fun p : ℝ × (Transverse × ℝ) => geometricChartAngle chart ((p.1,p.2.1),p.2.2)
    let label := fun p : ℝ × ℝ => periodicAngularInverse (geometricChartAngle chart) ((p.1,w),p.2)
    PeriodicBoozerGeometryAt B X ρ ζ angle label (fun p => T ((p.1,w),label p))
      (fun δ => pitch (δ,w)) pitchVariation w v meridionalRadius := by
  intro chart ρ ζ angle label
  let rad := geometricChartRadius chart
  let ht := geometricChartHeight chart
  let φ := geometricChartAngle chart
  let ψ := periodicAngularInverse φ
  have hAligned' (t : ℝ) : chart ((0,w),t) =
      meridionalRadius w • circleRadial t + w 1 • basisPhi := hAligned w hw t
  obtain ⟨hBase,hPeriodicChart⟩ :=
    geometricChartCoordinates_of_periodic_cartesian hRadius hRegular hPeriodic hAligned'
  let rearrange : (ℝ × (Transverse × ℝ)) → ((ℝ × Transverse) × ℝ) := fun p => ((p.1,p.2.1),p.2.2)
  have hRearrange : ContDiff ℝ 2 rearrange := by dsimp [rearrange]; fun_prop
  have hR (t : ℝ) : ContDiffAt ℝ 2 ρ (0,(w,t)) :=
    ContDiffAt.comp (g := rad) (f := rearrange) (0,(w,t)) (hBase t).1 hRearrange.contDiffAt
  have hZ (t : ℝ) : ContDiffAt ℝ 2 ζ (0,(w,t)) :=
    ContDiffAt.comp (g := ht) (f := rearrange) (0,(w,t)) (hBase t).2.1 hRearrange.contDiffAt
  have hAngle (t : ℝ) : ContDiffAt ℝ 2 angle (0,(w,t)) :=
    ContDiffAt.comp (g := φ) (f := rearrange) (0,(w,t)) (hBase t).2.2.2.2.2.2.2.1 hRearrange.contDiffAt
  have hLabel (t : ℝ) : ContDiffAt ℝ 2 label (0,t) :=
    ContDiffAt.comp (g := ψ) (f := fun p : ℝ × ℝ => ((p.1,w),p.2)) (0,t)
      (hBase t).2.2.2.2.2.2.1 (by fun_prop)
  have hL0 (t : ℝ) : label (0,t) = t := (hBase t).2.2.2.2.1
  have hR0 (t : ℝ) : ρ (0,(w,t)) = meridionalRadius w := (hBase t).2.2.1
  have hZ0 (t : ℝ) : ζ (0,(w,t)) = w 1 := (hBase t).2.2.2.1
  have hDelta : ContinuousAt (fun δ : ℝ => (δ,w)) 0 := by fun_prop
  have hSlices := hDelta.tendsto.eventually hPeriodicChart
  have hLabelD (t : ℝ) : DifferentiableAt ℝ (fun δ => label (δ,t)) 0 := by
    have he : DifferentiableAt ℝ (fun δ : ℝ => (δ,t)) 0 := by fun_prop
    exact ((hLabel t).differentiableAt (by norm_num)).comp 0 he
  have hQ (t : ℝ) : DifferentiableAt ℝ (fun δ => ((δ,w),label (δ,t))) 0 :=
    ((differentiableAt_id.prodMk (differentiableAt_const w))).prodMk (hLabelD t)
  have hQ0 (t : ℝ) : (((0 : ℝ),w),label (0,t)) = ((0,w),t) := by rw [hL0]
  have hT' (t : ℝ) : DifferentiableAt ℝ (fun δ => T ((δ,w),label (δ,t))) 0 := by
    have hTAt : DifferentiableAt ℝ T ((0,w),label (0,t)) := by rw [hQ0]; exact hT t
    exact hTAt.comp 0 (hQ t)
  refine ⟨hRadius,hR,hZ,hR0,hZ0,?_,?_,hSlices.mono (fun _ h => h.1),
    hSlices.mono (fun _ h => h.2.1),hPitch,hPitch0,hT',fun t => by rw [hL0,hT0],
    hLabelD,fun t => by rw [hL0]; exact hAngle t,?_,?_⟩
  · intro t
    filter_upwards [show ∀ᶠ a in 𝓝 w, a ∈ s from hs.mem_nhds hw] with a ha
    obtain ⟨hA,_⟩ := geometricChartCoordinates_of_periodic_cartesian (hRadiusAll a ha)
      (hRegularAll a ha) hPeriodic (hAligned a ha)
    exact (hA t).2.2.1
  · intro t
    let R := fun p : ℝ × ℝ => ρ (p.1,(w,p.2))
    let Z := fun p : ℝ × ℝ => ζ (p.1,(w,p.2))
    let q := fun δ => circularLinePosition R Z δ t
    have hX (f : ℝ × (Transverse × ℝ) → ℝ) (hf : ContDiffAt ℝ 2 f (0,(w,t))) :
        ContinuousAt (fun δ => f (δ,(w,t))) 0 :=
      ContinuousAt.comp (f := fun δ : ℝ => (δ,(w,t))) (x := (0 : ℝ)) hf.continuousAt (by fun_prop)
    have hq : ContinuousAt q 0 :=
      ((hX ρ (hR t)).smul continuousAt_const).add ((hX ζ (hZ t)).smul continuousAt_const)
    have hq0 : q 0 = X (0,transverseSlice t w) := by
      change ρ (0,(w,t)) • circleRadial t + ζ (0,(w,t)) • basisPhi = _
      rw [hR0,hZ0,hAligned w hw t]
    have hQref : ∀ᶠ δ in 𝓝 0, B (0,q δ) = cartesianToroidalReference (q δ) := by
      have hNear : (fun y => B (0,y)) =ᶠ[𝓝 (q 0)] cartesianToroidalReference := by
        rw [hq0]
        exact hReferenceField t
      exact hq.tendsto.eventually hNear
    filter_upwards [hQref,hSlices] with δ hδ hS
    rw [hδ]
    exact cartesianToroidalReference_circular ((hS.2.2 t).1.ne')
  · intro t
    rw [hL0]
    have hSlice : HasFDerivAt (fun p : Transverse × ℝ => (((0 : ℝ),p.1),p.2))
        (((ContinuousLinearMap.inr ℝ ℝ Transverse).comp (ContinuousLinearMap.fst ℝ Transverse ℝ)).prod
          (ContinuousLinearMap.snd ℝ Transverse ℝ)) (w,t) := by
      exact ((ContinuousLinearMap.inr ℝ ℝ Transverse).hasFDerivAt.comp (w,t)
        (ContinuousLinearMap.fst ℝ Transverse ℝ).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ Transverse ℝ).hasFDerivAt
    change fderiv ℝ (fun p : Transverse × ℝ => φ ((0,p.1),p.2)) (w,t) (0,1) = 1
    have he := ((hBase t).2.2.2.2.2.2.2.1.differentiableAt (by norm_num)).hasFDerivAt.comp (w,t) hSlice
    erw [he.fderiv]
    exact (hBase t).2.2.2.2.2.2.2.2
  · intro t
    have hRepresent : ∀ᶠ x in 𝓝 (0,w), ∀ s,
        chart (x,s) = rad (x,φ (x,s)) • circleRadial (φ (x,s)) + ht (x,φ (x,s)) • basisPhi := by
      filter_upwards [hPeriodicChart] with x hx s
      have h := hx.2.2 (φ (x,s))
      have he : ψ (x,φ (x,s)) = s := (hx.2.2 s).2.2.2
      have hPos : chart (x,ψ (x,φ (x,s))) = _ := h.2.1
      rw [he] at hPos
      exact hPos
    have hGerm := hDelta.tendsto.eventually (eventually_eventually_nhds.2 hRepresent)
    have hNearT : Tendsto (fun δ => ((δ,w),label (δ,t))) (𝓝 0) (𝓝 ((0,w),t)) := by
      rw [← hQ0 t]
      exact (hQ t).continuousAt.tendsto
    have hNearOld : Tendsto (fun δ => (δ,label (δ,t))) (𝓝 0) (𝓝 (0,t)) := by
      have hCont : ContinuousAt (fun δ : ℝ => (δ,label (δ,t))) 0 :=
        continuousAt_id.prodMk (hLabelD t).continuousAt
      have hTendsto : Tendsto (fun δ => (δ,label (δ,t))) (𝓝 0) (𝓝 (0,label (0,t))) := hCont.tendsto
      rw [hL0 t] at hTendsto
      exact hTendsto
    have hNearGeo : Tendsto (fun δ : ℝ => ((δ,w),t)) (𝓝 0) (𝓝 ((0,w),t)) := by
      have hCont : Continuous (fun δ : ℝ => ((δ,w),t)) := by fun_prop
      exact hCont.continuousAt.tendsto
    filter_upwards [hSlices,hGerm,hNearOld.eventually (hContra t),hNearT.eventually ((hRegular t).eventually (by norm_num)),
      hNearT.eventually ((hBase t).2.2.2.2.2.2.2.1.eventually (by norm_num)),
      hNearGeo.eventually ((hBase t).1.eventually (by norm_num)),
      hNearGeo.eventually ((hBase t).2.1.eventually (by norm_num))] with δ hPer hPos hDir hChart hAngleδ hRδ hZδ
    have hInv : angle (δ,(w,label (δ,t))) = t := (hPer.2.2 t).2.2.1
    let oldPoint := (w,label (δ,t))
    let insert := fun p : Transverse × ℝ => ((δ,p.1),p.2)
    have hInsert : ContDiff ℝ 2 insert := by dsimp [insert]; fun_prop
    refine ⟨hInv,⟨?_,?_,?_,?_,?_,?_⟩⟩
    · exact (hChart.comp oldPoint hInsert.contDiffAt).differentiableAt (by norm_num)
    · exact (hAngleδ.comp oldPoint hInsert.contDiffAt).differentiableAt (by norm_num)
    · rw [hInv]
      exact (hRδ.comp (w,t) hInsert.contDiffAt).differentiableAt (by norm_num)
    · rw [hInv]
      exact (hZδ.comp (w,t) hInsert.contDiffAt).differentiableAt (by norm_num)
    · have hproj : Tendsto (fun a : Transverse × ℝ => (δ,a.1)) (𝓝 oldPoint) (𝓝 (δ,w)) := by
        exact (continuous_const.prodMk continuous_fst).continuousAt.tendsto
      exact (hproj.eventually hPos).mono (fun a ha => ha a.2)
    · have hEq := (hPer.2.2 t).2.1
      change pairedBoozerChart X ((δ,w),label (δ,t)) = _ at hEq
      rw [hEq] at hDir
      exact hDir

/-- The physical bounds can start with a single normalized periodic
Cartesian Boozer family and its original vacuum covariant and contravariant
representations. The geometric angle, radius and height are constructed in
the proof, as are all Fourier traces and the measured fixed-label mode. -/
theorem vacuum_bounds_of_normalized_periodicCartesianBoozer (m : ℤ) (hm : 2 ≤ m.natAbs)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {chartRegion physicalRegion : Set (Vec3 ℝ)}
    {G fluxScale : ℝ → ℝ} {beta : ℝ × Transverse → ℝ} {shift fluxShape : Transverse → ℝ}
    {θ : Vec3 ℝ → ℝ} {T : (ℝ × Transverse) × ℝ → ℝ} {pitch : ℝ × Transverse → ℝ}
    (hs : IsOpen s) (h0s : 0 ∈ s) (hRadius : ∀ w ∈ s, 0 < meridionalRadius w)
    (hForm : UngaugedVacuumFormData B X s chartRegion physicalRegion G fluxScale beta shift fluxShape θ)
    (generator : Transverse → Transverse) (hAxis : generator 0 = 0)
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (hPitch : ∀ w ∈ s, DifferentiableAt ℝ (fun δ => pitch (δ,w)) 0)
    (hPitch0 : ∀ w ∈ s, pitch (0,w) = 0)
    (hT : ∀ w ∈ s, ∀ t, DifferentiableAt ℝ T ((0,w),t))
    (hT0 : ∀ w ∈ s, ∀ t, T ((0,w),t) = (meridionalRadius w)^2)
    (hReferenceField : ∀ w ∈ s, ∀ t, (fun q => B (0,q)) =ᶠ[𝓝 (X (0,transverseSlice t w))]
      cartesianToroidalReference)
    (hContra : ∀ w ∈ s, ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      fderiv ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1))
        (w,p.2) (pitch (p.1,w) • generator w,1) =
          T ((p.1,w),p.2) • B (p.1,pairedBoozerChart X ((p.1,w),p.2)))
    (hB : ∀ w ∈ s, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      ContDiffAt ℝ 2 B (0,p) ∧
        ∀ᶠ δ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧ divergence (fun q => B (δ,q)) p = 0) :
    let R := fun (w : Transverse) (p : ℝ × ℝ) => geometricChartRadius (pairedBoozerChart X) ((p.1,w),p.2)
    let Z := fun (w : Transverse) (p : ℝ × ℝ) => geometricChartHeight (pairedBoozerChart X) ((p.1,w),p.2)
    let P := complexDiskTaylor (chartStrengthMode m B R Z) 3
    diskCoeff P 0 0 = 0 → diskCoeff P 1 0 = 0 → diskCoeff P 0 1 = 0 →
    let x := (m : ℝ)^2
    let F := geometricAngularMode m (familyVariation (R 0))
    let Gm := geometricAngularMode m (familyVariation (Z 0))
    let g := diskStrengthJet P
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖Gm‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x F Gm ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) := by
  intro R Z P h0 h1 h2
  let chart := pairedBoozerChart X
  let ρ := fun p : ℝ × (Transverse × ℝ) => geometricChartRadius chart ((p.1,p.2.1),p.2.2)
  let ζ := fun p : ℝ × (Transverse × ℝ) => geometricChartHeight chart ((p.1,p.2.1),p.2.2)
  have hAligned (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      X (0,transverseSlice t w) = meridionalRadius w • circleRadial t + w 1 • basisPhi := by
    have hRef : X (0,transverseSlice t w) = centeredCylindricalChart (transverseSlice t w) :=
      hForm.referenceCoordinates (hForm.containsSlices w hw t)
    rw [hRef,transverseSlice_coordinates]
    ext i
    fin_cases i <;> simp [centeredCylindricalChart,meridionalRadius,circleRadial,basisPhi]
  have hRegular (w : Transverse) (hw : w ∈ s) (t : ℝ) : ContDiffAt ℝ 2 chart ((0,w),t) := by
    let insert : (ℝ × Transverse) × ℝ → ℝ × Vec3 ℝ := fun p => (p.1.1,transverseSlice p.2 p.1.2)
    have hCoord (i : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff
      (n := 2)
    have hInsert : ContDiff ℝ 2 insert := by
      apply contDiff_fst.fst.prodMk
      apply contDiff_pi.mpr
      intro i
      simp only [transverseSlice_coordinates]
      fin_cases i
      · exact (hCoord 0).comp contDiff_fst.snd
      · exact (hCoord 1).comp contDiff_fst.snd
      · exact contDiff_snd
    exact (hForm.jointRegular (transverseSlice t w) (hForm.containsSlices w hw t)).comp ((0,w),t)
      (show ContDiffAt ℝ 2 insert ((0,w),t) from hInsert.contDiffAt)
  have hGeometry (w : Transverse) (hw : w ∈ s) : ∃ angle label T' pitch' pitchVariation profile,
      PeriodicBoozerGeometryAt B X ρ ζ angle label T' pitch' pitchVariation w (generator w) profile := by
    let angle := fun p : ℝ × (Transverse × ℝ) => geometricChartAngle chart ((p.1,p.2.1),p.2.2)
    let label := fun p : ℝ × ℝ => periodicAngularInverse (geometricChartAngle chart) ((p.1,w),p.2)
    let pitch' := fun δ => pitch (δ,w)
    refine ⟨angle,label,fun p => T ((p.1,w),label p),pitch',deriv pitch' 0,meridionalRadius,?_⟩
    exact PeriodicBoozerGeometryAt.of_periodic_cartesian hs hw (hRadius w hw) (hRegular w hw)
      hPeriodic hAligned hRegular hRadius (hPitch w hw).hasDerivAt (hPitch0 w hw)
      (hT w hw) (hT0 w hw) (hReferenceField w hw) (hContra w hw)
  exact vacuum_bounds_of_exact_periodicBoozerChart m hm hs h0s hForm ρ ζ generator hAxis hGeometry hB h0 h1 h2

end GarrenBoozer.Vacuum
