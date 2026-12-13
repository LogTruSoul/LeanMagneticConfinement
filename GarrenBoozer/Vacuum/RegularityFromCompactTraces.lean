import GarrenBoozer.Foundations.CompactSpatialDerivativeTraces
import GarrenBoozer.Vacuum.FieldRegularityFromChart
import GarrenBoozer.Vacuum.PhysicalVacuumBounds

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

private theorem zeroSlice_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w : Transverse => transverseSlice 0 w) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [transverseSlice_coordinates] <;> fun_prop

private theorem zeroSlice_coordinates (a : Vec3 ℝ) :
    transverseSlice 0 (referenceDiskProjection a) = ![a 0,a 1,0] := by
  ext i
  fin_cases i <;> simp [transverseSlice_coordinates,referenceDiskProjection]

/-- The exact toroidal field has the requisite reference spatial
regularity on every open region disjoint from the cylindrical axis. -/
theorem cartesianToroidalReference_contDiffAt {n : WithTop ℕ∞} {p : Vec3 ℝ}
    (hp : p 0^2+p 1^2 ≠ 0) : ContDiffAt ℝ n cartesianToroidalReference p := by
  have h (j : Fin 3) : ContDiffAt ℝ n (fun p : Vec3 ℝ => p j) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.contDiffAt
  have hr : ContDiffAt ℝ n (fun q : Vec3 ℝ => (q 0^2+q 1^2)⁻¹) p :=
    (((h 0).pow 2).add ((h 1).pow 2)).inv hp
  have hv : ContDiffAt ℝ n (fun q : Vec3 ℝ => (![-q 1,q 0,0] : Vec3 ℝ)) p := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · exact (h 1).neg
    · exact h 0
    · exact contDiffAt_const
  exact hr.smul hv

/-- The finite spatial norms of the original chart recover joint
regularity both for the chart and for its actual spatial derivative,
while preserving spatial `C⁴` for its first variation. -/
theorem vacuumChart_jetRegularity_of_compactTraces {X : ℝ × Vec3 ℝ → Vec3 ℝ} {p : Vec3 ℝ}
    (h : CompactSpatialDerivativeTracesAt 4 (fun δ a => X (δ,a)) 0 p) :
    ContDiffAt ℝ 2 X (0,p) ∧
    ContDiffAt ℝ 2 (fun a : ℝ × Vec3 ℝ => fderiv ℝ (fun w => X (a.1,w)) a.2) (0,p) ∧
    ContDiffAt ℝ 4 (familyVariation X) p := by
  have hJoint : ContDiffAt ℝ 2 X (0,p) := h.contDiffAt_joint_two (by norm_num)
  refine ⟨hJoint,h.spatialDerivative.contDiffAt_joint_two (by norm_num),?_⟩
  have hV : ContDiffAt ℝ 4 (fun p => deriv (fun δ => X (δ,p)) 0) p := h.contDiffAt_parameterVariation
  apply hV.congr_of_eventuallyEq
  have hEmbed : ContinuousAt (fun q : Vec3 ℝ => ((0 : ℝ),q)) p := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hEmbed.tendsto.eventually (hJoint.eventually (by norm_num))] with q hq
  exact (hasDerivAt_familyVariation (hq.differentiableAt (by norm_num))).deriv.symm

/-- The physical joint `C²` vacuum field is recovered from the actual
chart and original exact disk covariant profiles. Its joint regularity
is derived from the local compact spatial norms of the chart and β. -/
theorem vacuumField_contDiffAt_of_disk_compactTraces {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {p : Vec3 ℝ}
    {I G : ℝ × ℝ → ℝ} {fluxScale : ℝ → ℝ} {beta : ℝ × Vec3 ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hpFlux : diskPsi (fluxScale 0) p < L)
    (hX : CompactSpatialDerivativeTracesAt 4 (fun δ a => X (δ,a)) 0 p)
    (hBeta : CompactSpatialDerivativeTracesAt 2 (fun δ a => beta (δ,a)) 0
      (transverseSlice 0 (referenceDiskProjection p)))
    (hInv : (fderiv ℝ (fun a => X (0,a)) p).IsInvertible)
    (hG : ContDiffAt ℝ 2 (fun δ => G (δ,0)) 0) (hScale : ContDiffAt ℝ 2 fluxScale 0)
    (hDisk : ∀ᶠ δ in 𝓝 0, CurrentFreeBoozerDiskAt (fun q => B (δ,q)) (fun a => X (δ,a))
      (fun ψ => I (δ,ψ)) (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (fluxScale δ) L) :
    ContDiffAt ℝ 2 B (0,X (0,p)) := by
  let beta' := fun q : ℝ × Transverse => beta (q.1,transverseSlice 0 q.2)
  have hBeta' : ContDiffAt ℝ 2 beta' (0,referenceDiskProjection p) :=
    (hBeta.contDiffAt_joint_two (by norm_num)).comp (0,referenceDiskProjection p)
      (contDiff_fst.contDiffAt.prodMk ((zeroSlice_contDiff (n := 2)).contDiffAt.comp _ contDiff_snd.contDiffAt))
  have hFlux : ContDiff ℝ 3 radialDiskFluxShape := by
    have h (i : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff
      (n := (3 : WithTop ℕ∞))
    exact (((h 0).pow 2).add ((h 1).pow 2)).div_const 2
  have hScaleFlux (δ : ℝ) : (fun a => fluxScale δ * radialDiskFluxShape (referenceDiskProjection a)) =
      diskPsi (fluxScale δ) := by
    funext a
    simp [radialDiskFluxShape,diskPsi,referenceDiskProjection,mul_div_assoc]
  have hScaleFlux' : ContinuousAt (fun a : ℝ × Vec3 ℝ => diskPsi (fluxScale a.1) a.2) (0,p) := by
    unfold diskPsi
    have hs : ContinuousAt (fun a : ℝ × Vec3 ℝ => fluxScale a.1) (0,p) :=
      ContinuousAt.comp (f := Prod.fst) hScale.continuousAt continuousAt_fst
    have hc (i : Fin 3) : ContinuousAt (fun a : ℝ × Vec3 ℝ => a.2 i) (0,p) :=
      ((continuous_apply i).comp continuous_snd).continuousAt
    exact (hs.mul (((hc 0).pow 2).add ((hc 1).pow 2))).div_const 2
  have hNear : ∀ᶠ a in 𝓝 (0,p), diskPsi (fluxScale a.1) a.2 < L :=
    hScaleFlux'.eventually (Iio_mem_nhds hpFlux)
  have hCov : ∀ᶠ a in 𝓝 (0,p), ∀ v : Vec3 ℝ,
      B (a.1,X a) ⬝ᵥ fderiv ℝ (fun p => X (a.1,p)) a.2 v =
        boozerOneForm (fun w => fluxScale a.1 * radialDiskFluxShape (referenceDiskProjection w))
          (fun _ => 0) (shiftedToroidalLabel (fun _ => 0)) (fun w => beta' (a.1,referenceDiskProjection w))
          (fun _ => 0) (fun _ => G (a.1,0)) a.2 v := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hDisk,hNear] with a hD ha v
    have h := hD.covariantRow hL a.2 ha v
    have hAngle : shiftedToroidalLabel (fun _ => 0) = fun a => a 2 := by ext a; simp [shiftedToroidalLabel]
    have hA : X (a.1,a.2) = X a := by cases a; rfl
    rw [hA] at h
    simpa [boozerOneForm,hScaleFlux a.1,hAngle,fderiv_diskPhi,beta',zeroSlice_coordinates,add_comm] using h
  obtain ⟨hX₂,hDX₂,_⟩ := vacuumChart_jetRegularity_of_compactTraces hX
  exact field_contDiffAt_of_shifted_fluxVacuumForm hX₂ hDX₂ hInv hBeta' hG hScale
    contDiffAt_const hFlux.contDiffAt hCov

private def sliceLinear : (Transverse × ℝ) →L[ℝ] Vec3 ℝ :=
  transverseInclusion.comp (ContinuousLinearMap.fst ℝ Transverse ℝ) +
    (ContinuousLinearMap.snd ℝ Transverse ℝ).smulRight basisPhi

private theorem sliceLinear_invertible : sliceLinear.IsInvertible := by
  let inv : Vec3 ℝ →L[ℝ] (Transverse × ℝ) := referenceDiskProjection.prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := inv)
  · apply ContinuousLinearMap.ext
    intro a
    change transverseSlice (a 2) (referenceDiskProjection a) = a
    ext i
    fin_cases i <;> simp [transverseSlice_coordinates,referenceDiskProjection]
  · apply ContinuousLinearMap.ext
    intro a
    change (referenceDiskProjection (transverseSlice a.2 a.1),transverseSlice a.2 a.1 2) = a
    rw [referenceDiskProjection_slice,transverseSlice_phi]

theorem referenceChart_regular_of_disk_compactTraces {X : ℝ × Vec3 ℝ → Vec3 ℝ}
    (hChart : CompactSpatialDerivativeTracesAt 4 (fun δ a => X (δ,a)) 0 (transverseSlice 0 0))
    (hInv : (fderiv ℝ (fun a => X (0,a)) (transverseSlice 0 0)).IsInvertible) :
    let chart := fun a : Transverse × ℝ => X (0,transverseSlice a.2 a.1)
    ContDiffAt ℝ 4 chart (0,0) ∧ (fderiv ℝ chart (0,0)).IsInvertible := by
  have hCenter : ContDiffAt ℝ 4 (fun a => X (0,a)) (sliceLinear (0,0)) := hChart.contDiffAt_spatialSlice
  refine ⟨hCenter.comp (0,0) sliceLinear.contDiff.contDiffAt,?_⟩
  change (fderiv ℝ ((fun a => X (0,a)) ∘ sliceLinear) (0,0)).IsInvertible
  rw [((hCenter.differentiableAt (by norm_num)).hasFDerivAt.comp (0,0) sliceLinear.hasFDerivAt).fderiv]
  exact hInv.comp sliceLinear_invertible

/-- Joint regularity in the physical vacuum theorem can be supplied by
the compact `C²`-in-spatial-`C⁴` chart traces and the `C²`-in-spatial-`C²`
traces of the original β. The reference physical domain is the image of
the indicated disk labels, on which the chart is regular. -/
theorem vacuum_modeWitness_of_currentFree_BoozerDisk_compactTraces (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {physicalRegion : Set (Vec3 ℝ)}
    {pitch : ℝ × Transverse → ℝ} {T : (ℝ × Transverse) × ℝ → ℝ}
    {I G : ℝ × ℝ → ℝ} {fluxScale rate : ℝ → ℝ} {beta : ℝ × Vec3 ℝ → ℝ} {L : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hPhys : IsOpen physicalRegion) (hL : 0 < L)
    (hMap : ∀ w ∈ s, ∀ t : ℝ, X (0,transverseSlice t w) ∈ physicalRegion)
    (hCover : ∀ q ∈ physicalRegion, ∃ w ∈ s, ∃ t : ℝ, q = X (0,transverseSlice t w))
    (hRadius : ∀ q ∈ physicalRegion, q 0 ^ 2 + q 1 ^ 2 ≠ 0)
    (hAxis : X (0,transverseSlice 0 0) = ![1,0,0])
    (hChart : ∀ w ∈ s, ∀ t : ℝ, CompactSpatialDerivativeTracesAt 4 (fun δ a => X (δ,a)) 0 (transverseSlice t w))
    (hInv : ∀ w ∈ s, ∀ t : ℝ, (fderiv ℝ (fun a => X (0,a)) (transverseSlice t w)).IsInvertible)
    (hFlux : ∀ w ∈ s, ∀ t : ℝ, diskPsi (fluxScale 0) (transverseSlice t w) < L)
    (hVacuum : ∀ q ∈ physicalRegion, ∀ᶠ δ in 𝓝 0,
      curl (fun p => B (δ,p)) q = 0 ∧ divergence (fun p => B (δ,p)) q = 0)
    (hBeta : ∀ w ∈ s, CompactSpatialDerivativeTracesAt 2 (fun δ a => beta (δ,a)) 0 (transverseSlice 0 w))
    (hG : ContDiffAt ℝ 2 (fun δ => G (δ,0)) 0) (hScale : ContDiffAt ℝ 2 fluxScale 0)
    (hDisk : ∀ᶠ δ in 𝓝 0, CurrentFreeBoozerDiskAt (fun q => B (δ,q)) (fun a => X (δ,a))
      (fun ψ => I (δ,ψ)) (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (fluxScale δ) L)
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (hPitch : ∀ w ∈ s, DifferentiableAt ℝ (fun δ => pitch (δ,w)) 0)
    (hRate : ContinuousAt rate 0)
    (hRadial : ∀ w ∈ s, pitch (0,w) = rate (w 0^2+w 1^2))
    (hSlope : fderiv ℝ (fun w : Transverse =>
      let b := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b)) 0 (transverseBasis 0) ≠ 0)
    (hQA : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, let b := B (0,X (0,transverseSlice t w));
      let b₀ := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b) = Real.sqrt (b₀ ⬝ᵥ b₀))
    (hT : ∀ w ∈ s, ∀ t, DifferentiableAt ℝ T ((0,w),t))
    (hT0 : ∀ w ∈ s, ∀ t, let q := X (0,transverseSlice t w); T ((0,w),t) = q 0 ^ 2 + q 1 ^ 2)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference physicalRegion)
    (hContra : ∀ w ∈ s, ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      fderiv ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1))
        (w,p.2) (pitch (p.1,w) • poloidalGenerator w,1) =
          T ((p.1,w),p.2) • B (p.1,X (p.1,transverseSlice p.2 w))) :
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ, VacuumBoozerModeWitness m B X relabel phase := by
  obtain ⟨hChartCenter,hInvCenter⟩ :=
    referenceChart_regular_of_disk_compactTraces (hChart 0 h0s 0) (hInv 0 h0s 0)
  have hFieldReg : ContDiffOn ℝ 4 (fun q => B (0,q)) physicalRegion := by
    have hTorus : ContDiffOn ℝ 4 cartesianToroidalReference physicalRegion :=
      fun q hq => (cartesianToroidalReference_contDiffAt (hRadius q hq)).contDiffWithinAt
    exact hTorus.congr hReference
  have hB (q : Vec3 ℝ) (hq : q ∈ physicalRegion) : ContDiffAt ℝ 2 B (0,q) ∧
      ∀ᶠ δ in 𝓝 0, curl (fun p => B (δ,p)) q = 0 ∧ divergence (fun p => B (δ,p)) q = 0 := by
    refine ⟨?_,hVacuum q hq⟩
    obtain ⟨w,hw,t,rfl⟩ := hCover q hq
    have hBeta' : CompactSpatialDerivativeTracesAt 2 (fun δ a => beta (δ,a)) 0
        (transverseSlice 0 (referenceDiskProjection (transverseSlice t w))) := by
      rw [referenceDiskProjection_slice]
      exact hBeta w hw
    exact vacuumField_contDiffAt_of_disk_compactTraces hL (hFlux w hw t) (hChart w hw t) hBeta'
      (hInv w hw t) hG hScale hDisk
  have hS : ∀ᶠ w in 𝓝 (0 : Transverse), w ∈ s := hs.mem_nhds h0s
  obtain ⟨u,hu,huOpen,hu0⟩ := mem_nhds_iff.mp (hS.and hQA)
  exact vacuum_modeWitness_of_currentFree_BoozerDisk_family m hm huOpen hu0 hPhys hL
    (fun w hw => hMap w (hu hw).1) hRadius hAxis hChartCenter hInvCenter
    (fun w hw t => (vacuumChart_jetRegularity_of_compactTraces (hChart w (hu hw).1 t)).1)
    (fun w hw t => (vacuumChart_jetRegularity_of_compactTraces (hChart w (hu hw).1 t)).2.2) hFieldReg hB
    (fun w hw => (hBeta w (hu hw).1).contDiffAt_joint_two (by norm_num)) (hG.differentiableAt (by norm_num))
    (hScale.differentiableAt (by norm_num)) hDisk hPeriodic (fun w hw => hPitch w (hu hw).1) hRate
    (fun w hw => hRadial w (hu hw).1) hSlope (fun _ hw => (hu hw).2)
    (fun w hw => hT w (hu hw).1) (fun w hw => hT0 w (hu hw).1) hReference (fun w hw => hContra w (hu hw).1)


/-- Projection to the physical RMS estimates in the original API. -/
theorem vacuum_bounds_of_currentFree_BoozerDisk_compactTraces (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {physicalRegion : Set (Vec3 ℝ)}
    {pitch : ℝ × Transverse → ℝ} {T : (ℝ × Transverse) × ℝ → ℝ}
    {I G : ℝ × ℝ → ℝ} {fluxScale rate : ℝ → ℝ} {beta : ℝ × Vec3 ℝ → ℝ} {L : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hPhys : IsOpen physicalRegion) (hL : 0 < L)
    (hMap : ∀ w ∈ s, ∀ t : ℝ, X (0,transverseSlice t w) ∈ physicalRegion)
    (hCover : ∀ q ∈ physicalRegion, ∃ w ∈ s, ∃ t : ℝ, q = X (0,transverseSlice t w))
    (hRadius : ∀ q ∈ physicalRegion, q 0 ^ 2 + q 1 ^ 2 ≠ 0)
    (hAxis : X (0,transverseSlice 0 0) = ![1,0,0])
    (hChart : ∀ w ∈ s, ∀ t : ℝ, CompactSpatialDerivativeTracesAt 4 (fun δ a => X (δ,a)) 0 (transverseSlice t w))
    (hInv : ∀ w ∈ s, ∀ t : ℝ, (fderiv ℝ (fun a => X (0,a)) (transverseSlice t w)).IsInvertible)
    (hFlux : ∀ w ∈ s, ∀ t : ℝ, diskPsi (fluxScale 0) (transverseSlice t w) < L)
    (hVacuum : ∀ q ∈ physicalRegion, ∀ᶠ δ in 𝓝 0,
      curl (fun p => B (δ,p)) q = 0 ∧ divergence (fun p => B (δ,p)) q = 0)
    (hBeta : ∀ w ∈ s, CompactSpatialDerivativeTracesAt 2 (fun δ a => beta (δ,a)) 0 (transverseSlice 0 w))
    (hG : ContDiffAt ℝ 2 (fun δ => G (δ,0)) 0) (hScale : ContDiffAt ℝ 2 fluxScale 0)
    (hDisk : ∀ᶠ δ in 𝓝 0, CurrentFreeBoozerDiskAt (fun q => B (δ,q)) (fun a => X (δ,a))
      (fun ψ => I (δ,ψ)) (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (fluxScale δ) L)
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (hPitch : ∀ w ∈ s, DifferentiableAt ℝ (fun δ => pitch (δ,w)) 0)
    (hRate : ContinuousAt rate 0)
    (hRadial : ∀ w ∈ s, pitch (0,w) = rate (w 0^2+w 1^2))
    (hSlope : fderiv ℝ (fun w : Transverse =>
      let b := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b)) 0 (transverseBasis 0) ≠ 0)
    (hQA : ∀ w ∈ s, ∀ t : ℝ, let b := B (0,X (0,transverseSlice t w));
      let b₀ := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b) = Real.sqrt (b₀ ⬝ᵥ b₀))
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
  have hS : ∀ᶠ w in 𝓝 (0 : Transverse), w ∈ s := hs.mem_nhds h0s
  obtain ⟨relabel,phase,h⟩ := vacuum_modeWitness_of_currentFree_BoozerDisk_compactTraces m hm hs h0s hPhys hL hMap hCover hRadius hAxis hChart hInv hFlux hVacuum hBeta hG hScale hDisk hPeriodic hPitch hRate hRadial hSlope (hS.mono hQA) hT hT0 hReference hContra
  exact ⟨relabel,phase,h.bounds⟩

end GarrenBoozer.Vacuum
