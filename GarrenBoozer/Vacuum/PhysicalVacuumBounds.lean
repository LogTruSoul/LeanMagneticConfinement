import GarrenBoozer.Vacuum.ReferenceQABounds
import GarrenBoozer.Vacuum.DiskVacuumProfiles

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

private theorem referenceSlice_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w : Transverse => transverseSlice 0 w) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [transverseSlice_coordinates] <;> fun_prop

/-- The vacuum RMS estimates from an exact current-free periodic Boozer
disk family with QA at the toroidal reference. The input uses original
covariant profiles, the actual Euclidean field equations and the original
contravariant direction. The flux-only covector, zero reference pitch and
cylindrical reference reparametrization are derived inside the proof. -/
theorem vacuum_modeWitness_of_currentFree_BoozerDisk_family (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {physicalRegion : Set (Vec3 ℝ)}
    {pitch : ℝ × Transverse → ℝ} {T : (ℝ × Transverse) × ℝ → ℝ}
    {I G : ℝ × ℝ → ℝ} {fluxScale rate : ℝ → ℝ} {beta : ℝ × Vec3 ℝ → ℝ} {L : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hPhys : IsOpen physicalRegion) (hL : 0 < L)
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
    (hBeta : ∀ w ∈ s, ContDiffAt ℝ 2 beta (0,transverseSlice 0 w))
    (hG : DifferentiableAt ℝ (fun δ => G (δ,0)) 0) (hScale : DifferentiableAt ℝ fluxScale 0)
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
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ, VacuumBoozerModeWitness m B X relabel phase := by
  let s' := s ∩ {w : Transverse | diskPsi (fluxScale 0) (transverseSlice 0 w) < L}
  have hs' : IsOpen s' := hs.inter (isOpen_lt
    ((contDiff_diskPsi (fluxScale 0)).continuous.comp (referenceSlice_contDiff (n := 0)).continuous) continuous_const)
  have h0' : (0 : Transverse) ∈ s' := ⟨h0s,by simpa [transverseSlice_coordinates,diskPsi] using hL⟩
  have hBeta' (w : Transverse) (hw : w ∈ s') :
      ContDiffAt ℝ 2 (fun p : ℝ × Transverse => beta (p.1,transverseSlice 0 p.2)) (0,w) :=
    (hBeta w hw.1).comp (0,w) (contDiff_fst.contDiffAt.prodMk
      ((referenceSlice_contDiff (n := 2)).contDiffAt.comp (0,w) contDiff_snd.contDiffAt))
  have hCovNear : ∀ᶠ δ in 𝓝 0, ∀ a : Vec3 ℝ, diskPsi (fluxScale δ) a < L → ∀ v : Vec3 ℝ,
      B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun a => X (δ,a)) a v =
        beta (δ,![a 0,a 1,0]) * fderiv ℝ (diskPsi (fluxScale δ)) a v + G (δ,0) * v 2 :=
    hDisk.mono (fun _ h => h.covariantRow hL)
  have hCov := vacuum_covariant_family_on_original_slices hScale.continuousAt
    (fun w (hw : w ∈ s') => hw.2) hCovNear
  exact vacuum_modeWitness_of_QAReference_periodicCartesianBoozer m hm hs' h0' hPhys
    (fun w hw => hMap w hw.1) hRadius hAxis hC hInv
    (fun w hw => hJoint w hw.1) (fun w hw => hVariation w hw.1) hFieldReg hB hBeta' hG hScale hCov hPeriodic
    (fun w hw => hPitch w hw.1) hRate (fun w hw => hRadial w hw.1) hSlope (fun w hw => hQA w hw.1)
    (fun w hw => hT w hw.1) (fun w hw => hT0 w hw.1) hReference (fun w hw => hContra w hw.1)


/-- Projection to the physical RMS estimates in the original API. -/
theorem vacuum_bounds_of_currentFree_BoozerDisk_family (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {physicalRegion : Set (Vec3 ℝ)}
    {pitch : ℝ × Transverse → ℝ} {T : (ℝ × Transverse) × ℝ → ℝ}
    {I G : ℝ × ℝ → ℝ} {fluxScale rate : ℝ → ℝ} {beta : ℝ × Vec3 ℝ → ℝ} {L : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hPhys : IsOpen physicalRegion) (hL : 0 < L)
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
    (hBeta : ∀ w ∈ s, ContDiffAt ℝ 2 beta (0,transverseSlice 0 w))
    (hG : DifferentiableAt ℝ (fun δ => G (δ,0)) 0) (hScale : DifferentiableAt ℝ fluxScale 0)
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
  obtain ⟨relabel,phase,h⟩ := vacuum_modeWitness_of_currentFree_BoozerDisk_family m hm hs h0s hPhys hL hMap hRadius hAxis hC hInv hJoint hVariation hFieldReg hB hBeta hG hScale hDisk hPeriodic hPitch hRate hRadial hSlope hQA hT hT0 hReference hContra
  exact ⟨relabel,phase,h.bounds⟩

end GarrenBoozer.Vacuum
