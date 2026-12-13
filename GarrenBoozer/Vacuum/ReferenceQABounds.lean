import GarrenBoozer.Vacuum.OriginalBoozerVacuumBounds
import GarrenBoozer.Vacuum.ZeroPitchFromQA

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

private theorem diskPsi_two_eq_radius_squared (q : Vec3 ℝ) :
    diskPsi 2 q = q 0 ^ 2 + q 1 ^ 2 := by unfold diskPsi; ring

/-- At a quasi-axisymmetric reference with regular nonzero linear strength
coefficient, the physical contravariant law discharges the reference
pitch premise of the fixed-coordinate bounds. -/
theorem referencePitch_eq_zero_of_QA_Boozer_family {X B : ℝ × Vec3 ℝ → Vec3 ℝ}
    {s : Set Transverse} {pitch : ℝ × Transverse → ℝ} {T : (ℝ × Transverse) × ℝ → ℝ}
    {rate : ℝ → ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s)
    (hAxis : X (0,transverseSlice 0 0) = ![1,0,0])
    (hC : ContDiffAt ℝ 1 (fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)) (0,0))
    (hRate : ContinuousAt rate 0)
    (hRadial : ∀ w ∈ s, pitch (0,w) = rate (w 0^2+w 1^2))
    (hRadius : ∀ w ∈ s, ∀ t : ℝ, let q := X (0,transverseSlice t w); q 0^2+q 1^2 ≠ 0)
    (hT0 : ∀ w ∈ s, ∀ t : ℝ, let q := X (0,transverseSlice t w); T ((0,w),t) = q 0^2+q 1^2)
    (hBase : ∀ w ∈ s, ∀ t : ℝ, B (0,X (0,transverseSlice t w)) =
      cartesianToroidalReference (X (0,transverseSlice t w)))
    (hSlope : fderiv ℝ (fun w : Transverse =>
      let b := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b)) 0 (transverseBasis 0) ≠ 0)
    (hQA : ∀ w ∈ s, ∀ t : ℝ, let b := B (0,X (0,transverseSlice t w));
      let b₀ := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b) = Real.sqrt (b₀ ⬝ᵥ b₀))
    (hContra : ∀ w ∈ s, ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      fderiv ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1))
        (w,p.2) (pitch (p.1,w) • poloidalGenerator w,1) =
          T ((p.1,w),p.2) • B (p.1,X (p.1,transverseSlice p.2 w))) :
    ∀ᶠ w : Transverse in 𝓝 0, pitch (0,w) = 0 := by
  let chart := fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)
  have hAxisRadius : 0 < diskPsi 2 (chart (0,0)) := by
    change 0 < diskPsi 2 (X (0,transverseSlice 0 0))
    rw [hAxis,diskPsi_two_eq_radius_squared]
    norm_num
  have hDom : ∀ᶠ w : Transverse in 𝓝 0, w ∈ s := hs.mem_nhds h0s
  have hEq : (fun w : Transverse => let b := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b))
      =ᶠ[𝓝 0] fun w => let b := cartesianToroidalReference (chart (w,0)); Real.sqrt (b ⬝ᵥ b) := by
    filter_upwards [hDom] with w hw
    dsimp only [chart]
    rw [hBase w hw 0]
  have hD : fderiv ℝ (fun w : Transverse => let b := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b)) 0 =
      fderiv ℝ (fun w : Transverse => let b := cartesianToroidalReference (chart (w,0)); Real.sqrt (b ⬝ᵥ b)) 0 :=
    hEq.fderiv_eq
  rw [hD] at hSlope
  have hQA' : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let q := chart (w,t)
      let b := cartesianToroidalReference q
      let b₀ := cartesianToroidalReference (chart (w,0))
      diskPsi 2 q ≠ 0 ∧ Real.sqrt (b ⬝ᵥ b) = Real.sqrt (b₀ ⬝ᵥ b₀) := by
    filter_upwards [hDom] with w hw t
    dsimp only [chart]
    refine ⟨?_,?_⟩
    · rw [diskPsi_two_eq_radius_squared]
      exact hRadius w hw t
    · simpa only [hBase w hw t,hBase w hw 0] using hQA w hw t
  have hRot : ∀ᶠ w : Transverse in 𝓝 0,
      fderiv ℝ chart (w,0) (rate (w 0^2+w 1^2) • poloidalGenerator w,1) =
        ![-chart (w,0) 1,chart (w,0) 0,0] := by
    filter_upwards [hDom] with w hw
    have hE := (hContra w hw 0).self_of_nhds
    dsimp only at hE
    rw [hRadial w hw,hT0 w hw 0,hBase w hw 0] at hE
    unfold cartesianToroidalReference at hE
    rw [smul_smul,mul_inv_cancel₀ (hRadius w hw 0),one_smul] at hE
    exact hE
  filter_upwards [hDom,referencePitch_eq_zero_of_QA_strength hC hRate hAxisRadius hSlope hQA' hRot] with w hw hr
  exact (hRadial w hw).trans hr

/-- The vacuum RMS bounds from an arbitrary transverse Boozer chart with
actual QA at the toroidal reference. The pitch-zero gauge is derived from
the original flux profile and reference strength. -/
theorem vacuum_modeWitness_of_QAReference_periodicCartesianBoozer (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {physicalRegion : Set (Vec3 ℝ)}
    {pitch : ℝ × Transverse → ℝ} {T : (ℝ × Transverse) × ℝ → ℝ}
    {G fluxScale rate : ℝ → ℝ} {beta : ℝ × Transverse → ℝ}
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
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ, VacuumBoozerModeWitness m B X relabel phase := by
  have hZero := referencePitch_eq_zero_of_QA_Boozer_family hs h0s hAxis (hC.of_le (by norm_num))
    hRate hRadial (fun w hw t => hRadius _ (hMap w hw t)) hT0 (fun w hw t => hReference (hMap w hw t))
    hSlope hQA hContra
  obtain ⟨s', hSub, hOpen, hCenter⟩ := mem_nhds_iff.mp ((show ∀ᶠ w in 𝓝 0, w ∈ s from hs.mem_nhds h0s).and hZero)
  exact vacuum_modeWitness_of_zeroPitch_periodicCartesianBoozer m hm hOpen hCenter hPhys
    (fun w hw => hMap w (hSub hw).1) hRadius hAxis hC hInv
    (fun w hw => hJoint w (hSub hw).1) (fun w hw => hVariation w (hSub hw).1) hFieldReg hB
    (fun w hw => hBeta w (hSub hw).1) hG hScale (fun w hw => hCov w (hSub hw).1) hPeriodic
    (fun w hw => hPitch w (hSub hw).1) (fun _ hw => (hSub hw).2)
    (fun w hw => hT w (hSub hw).1) (fun w hw => hT0 w (hSub hw).1) hReference (fun w hw => hContra w (hSub hw).1)


/-- Projection to the physical RMS estimates in the original API. -/
theorem vacuum_bounds_of_QAReference_periodicCartesianBoozer (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {physicalRegion : Set (Vec3 ℝ)}
    {pitch : ℝ × Transverse → ℝ} {T : (ℝ × Transverse) × ℝ → ℝ}
    {G fluxScale rate : ℝ → ℝ} {beta : ℝ × Transverse → ℝ}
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
  obtain ⟨relabel,phase,h⟩ := vacuum_modeWitness_of_QAReference_periodicCartesianBoozer m hm hs h0s hPhys hMap hRadius hAxis hC hInv hJoint hVariation hFieldReg hB hBeta hG hScale hCov hPeriodic hPitch hRate hRadial hSlope hQA hT hT0 hReference hContra
  exact ⟨relabel,phase,h.bounds⟩

end GarrenBoozer.Vacuum
