import GarrenBoozer.Vacuum.RegularityFromCompactTraces
import GarrenBoozer.Vacuum.ToroidalPeriodNormalization

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

theorem CurrentFreeBoozerDiskAt.fluxProfiles {B X : Vec3 ℝ → Vec3 ℝ}
    {I G : ℝ → ℝ} {beta : Vec3 ℝ → ℝ} {scale L : ℝ} (hL : 0 < L)
    (h : CurrentFreeBoozerDiskAt B X I G beta scale L) :
    ∀ ψ ∈ Icc 0 L, I ψ = 0 ∧ G ψ = G 0 := by
  have hProfiles := vacuum_Boozer_profiles_of_exact_disk h.positiveScale h.currentContinuous h.toroidalContinuous
    h.currentDifferentiable h.toroidalDifferentiable (h.axisCurrent_zero hL) h.betaPeriodic
    (fun ψ hψ θ φ => h.diskGeometry (polarDiskPosition scale ψ θ φ)
      (by rwa [diskPsi_polarDiskPosition h.positiveScale hψ.1.le]))
  exact hProfiles.1

private theorem fieldStrengthSquared_nonneg (B : Vec3 ℝ) : 0 ≤ B ⬝ᵥ B := by
  simp only [dotProduct,Fin.sum_univ_three]
  nlinarith [sq_nonneg (B 0),sq_nonneg (B 1),sq_nonneg (B 2)]

/-- Exact scale `T=H/b²` from the original disk coordinate fields after
vacuum closure, with the denominator the physical Euclidean strength. -/
theorem diskCoordinateScale_eq_of_currentFree {B X : Vec3 ℝ → Vec3 ℝ}
    {I G iota : ℝ → ℝ} {beta b : Vec3 ℝ → ℝ} {scale L : ℝ} {a : Vec3 ℝ} (hL : 0 < L)
    (h : CurrentFreeBoozerDiskAt B X I G beta scale L) (ha : diskPsi scale a ∈ Icc 0 L)
    (hb : b a = Real.sqrt (B (X a) ⬝ᵥ B (X a))) :
    (evaluateDiskCoordinates a scale 0 iota I G beta b).T = G 0 / (B (X a) ⬝ᵥ B (X a)) := by
  obtain ⟨hI,hG⟩ := h.fluxProfiles hL _ ha
  change (G (diskPsi scale a) + iota (diskPsi scale a)*I (diskPsi scale a)) / (b a)^2 = _
  rw [hI,hG,mul_zero,add_zero,hb,Real.sq_sqrt (fieldStrengthSquared_nonneg (B (X a)))]

/-- Exact Cartesian squared strength of the reference toroidal field. -/
theorem cartesianToroidalReference_normSq (q : Vec3 ℝ) (h : q 0^2+q 1^2 ≠ 0) :
    cartesianToroidalReference q ⬝ᵥ cartesianToroidalReference q = (q 0^2+q 1^2)⁻¹ := by
  have h' : diskPsi 2 q = q 0^2+q 1^2 := by unfold diskPsi; ring
  have hStrength := cartesianToroidalReference_measured_strength q (by rwa [h'])
  have hSquared := congrArg (fun x : ℝ => x^2) hStrength
  rw [Real.sq_sqrt (fieldStrengthSquared_nonneg (cartesianToroidalReference q)),h',inv_pow,
    Real.sq_sqrt (by positivity)] at hSquared
  exact hSquared

/-- The actual vacuum contravariant metric factor of the chart family. -/
noncomputable def physicalVacuumScale (B X : ℝ × Vec3 ℝ → Vec3 ℝ) (G : ℝ × ℝ → ℝ)
    (p : (ℝ × Transverse) × ℝ) : ℝ :=
  let q := B (p.1.1,X (p.1.1,transverseSlice p.2 p.1.2))
  G (p.1.1,0)/(q ⬝ᵥ q)

/-- A normalized physical vacuum scale has the stated squared cylindrical
radius as its reference value. -/
theorem physicalVacuumScale_reference {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {G : ℝ × ℝ → ℝ}
    {w : Transverse} {t : ℝ} (hG : G (0,0) = 1)
    (hR : let q := X (0,transverseSlice t w); q 0^2+q 1^2 ≠ 0)
    (hBase : B (0,X (0,transverseSlice t w)) = cartesianToroidalReference (X (0,transverseSlice t w))) :
    let q := X (0,transverseSlice t w)
    physicalVacuumScale B X G ((0,w),t) = q 0^2+q 1^2 := by
  dsimp only [physicalVacuumScale]
  rw [hBase,cartesianToroidalReference_normSq _ hR,hG,one_div,inv_inv]

/-- At a nonsingular physical reference position, the vacuum scale is
differentiable by the ordinary finite chain rule. -/
theorem physicalVacuumScale_differentiableAt {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {G : ℝ × ℝ → ℝ}
    {w : Transverse} {t : ℝ} (hX : DifferentiableAt ℝ X (0,transverseSlice t w))
    (hB : DifferentiableAt ℝ B (0,X (0,transverseSlice t w)))
    (hG : DifferentiableAt ℝ (fun δ => G (δ,0)) 0)
    (hR : let q := X (0,transverseSlice t w); q 0^2+q 1^2 ≠ 0)
    (hBase : B (0,X (0,transverseSlice t w)) = cartesianToroidalReference (X (0,transverseSlice t w))) :
    DifferentiableAt ℝ (physicalVacuumScale B X G) ((0,w),t) := by
  let X' := fun p : (ℝ × Transverse) × ℝ => X (p.1.1,transverseSlice p.2 p.1.2)
  let A := fun p : (ℝ × Transverse) × ℝ => B (p.1.1,X' p)
  have hP : DifferentiableAt ℝ (fun p : (ℝ × Transverse) × ℝ => p.1.1) ((0,w),t) :=
    differentiableAt_fst.comp _ differentiableAt_fst
  have hS : DifferentiableAt ℝ (fun p : (ℝ × Transverse) × ℝ => transverseSlice p.2 p.1.2) ((0,w),t) := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i <;> simp [transverseSlice_coordinates] <;> fun_prop
  have hDX : DifferentiableAt ℝ X' ((0,w),t) := hX.comp ((0,w),t) (hP.prodMk hS)
  have hA : DifferentiableAt ℝ A ((0,w),t) := hB.comp ((0,w),t) (hP.prodMk hDX)
  have hDenom : DifferentiableAt ℝ (fun p => A p ⬝ᵥ A p) ((0,w),t) := by
    simp only [dotProduct,Fin.sum_univ_three]
    have h (i : Fin 3) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt.comp
      ((0,w),t) hA
    exact (((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2))
  have hDenomNZ : A ((0,w),t) ⬝ᵥ A ((0,w),t) ≠ 0 := by
    change B (0,X (0,transverseSlice t w)) ⬝ᵥ B (0,X (0,transverseSlice t w)) ≠ 0
    rw [hBase,cartesianToroidalReference_normSq _ hR]
    exact inv_ne_zero hR
  have hNum : DifferentiableAt ℝ (fun p : (ℝ × Transverse) × ℝ => G (p.1.1,0)) ((0,w),t) :=
    DifferentiableAt.comp ((0,w),t) (g := fun δ : ℝ => G (δ,0)) hG hP
  change DifferentiableAt ℝ (fun p : (ℝ × Transverse) × ℝ => G (p.1.1,0) / (A p ⬝ᵥ A p)) ((0,w),t)
  simp only [div_eq_mul_inv]
  exact hNum.mul (hDenom.inv hDenomNZ)

/-- The exact vacuum direction on the original axis produces the scaled
circular evolution. Its positive embedded period forces `G(0,0)=1`. -/
theorem physicalVacuumScale_toroidalPeriod_one {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {G : ℝ × ℝ → ℝ}
    (hG : 0 < G (0,0)) (hAxis : X (0,transverseSlice 0 0) = ![1,0,0])
    (hPeriodic : Function.Periodic (fun t => X (0,transverseSlice t 0)) (2*Real.pi))
    (hEmbedded : InjOn (fun t => X (0,transverseSlice t 0)) (Ico 0 (2*Real.pi)))
    (hRegular : ∀ t : ℝ,
      DifferentiableAt ℝ (fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)) (0,t))
    (hRadius : ∀ t : ℝ, let q := X (0,transverseSlice t 0); q 0^2+q 1^2 ≠ 0)
    (hReference : ∀ t : ℝ, B (0,X (0,transverseSlice t 0)) = cartesianToroidalReference (X (0,transverseSlice t 0)))
    (hDirection : ∀ t : ℝ,
      fderiv ℝ (fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)) (0,t) (0,1) =
        physicalVacuumScale B X G ((0,0),t) • B (0,X (0,transverseSlice t 0))) :
    G (0,0) = 1 := by
  apply toroidalPeriod_eq_one_of_embedded_axis hG hAxis hPeriodic hEmbedded
  intro t
  let q := X (0,transverseSlice t 0)
  let r := q 0^2+q 1^2
  have hRadius' : r ≠ 0 := hRadius t
  have hAxisEq : physicalVacuumScale B X G ((0,0),t) • B (0,q) = G (0,0) • ![-q 1,q 0,0] := by
    have hR := cartesianToroidalReference_normSq q hRadius'
    change (G (0,0)/(B (0,q) ⬝ᵥ B (0,q))) • B (0,q) = _
    rw [show B (0,q) = cartesianToroidalReference q from hReference t,hR]
    unfold cartesianToroidalReference
    change (G (0,0)/r⁻¹) • (r⁻¹ • ![-q 1,q 0,0]) = _
    rw [div_inv_eq_mul,smul_smul,mul_assoc,mul_inv_cancel₀ hRadius',mul_one]
  have hPath : HasDerivAt (fun t : ℝ => ((0 : Transverse),t)) (0,1) t := by
    simpa using (hasDerivAt_const t (0 : Transverse)).prodMk (hasDerivAt_id t)
  have h := (hRegular t).hasFDerivAt.comp_hasDerivAt t hPath
  rw [hDirection t,hAxisEq] at h
  exact h

/-- The transverse rotation rate at an original disk label, for `N=0`. -/
noncomputable def physicalBoozerPitch (iota : ℝ × ℝ → ℝ) (scale : ℝ → ℝ) (p : ℝ × Transverse) : ℝ :=
  iota (p.1,diskPsi (scale p.1) (transverseSlice 0 p.2))

theorem physicalBoozerPitch_reference {iota : ℝ × ℝ → ℝ} {scale : ℝ → ℝ} (w : Transverse) :
    physicalBoozerPitch iota scale (0,w) = iota (0,scale 0*(w 0^2+w 1^2)/2) := by
  simp [physicalBoozerPitch,diskPsi,transverseSlice_coordinates]

private theorem transverseSlice_poloidalDirection {w : Transverse} {t rate : ℝ} :
    transverseSlice 1 (rate • poloidalGenerator w) =
      ![-rate * transverseSlice t w 1, rate * transverseSlice t w 0,1] := by
  ext i
  fin_cases i <;> simp [transverseSlice_coordinates,poloidalGenerator,transverseBasis]

set_option maxHeartbeats 500000 in
/-- The original exact disk contravariant representation and vacuum
closure imply the physical labeled-chart direction with the actual
metric factor and the original rotational transform. -/
theorem physicalVacuumDirection_of_exact_disk_family
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {I G iota : ℝ × ℝ → ℝ} {beta b : ℝ × Vec3 ℝ → ℝ}
    {scale : ℝ → ℝ} {L : ℝ} {w : Transverse} {t : ℝ} (hL : 0 < L)
    (hScale : ContinuousAt scale 0)
    (hFlux : diskPsi (scale 0) (transverseSlice 0 w) < L)
    (hDisk : ∀ᶠ δ in 𝓝 0, CurrentFreeBoozerDiskAt (fun q => B (δ,q)) (fun a => X (δ,a))
      (fun ψ => I (δ,ψ)) (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (scale δ) L)
    (hDirection : ∀ᶠ δ in 𝓝 0, ∀ a : Vec3 ℝ, diskPsi (scale δ) a < L →
      let c := evaluateDiskCoordinates a (scale δ) 0 (fun ψ => iota (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (fun a => b (δ,a))
      DifferentiableAt ℝ (fun p => X (δ,p)) a ∧
      b (δ,a) = Real.sqrt (B (δ,X (δ,a)) ⬝ᵥ B (δ,X (δ,a))) ∧
      fderiv ℝ (fun p => X (δ,p)) a c.direction = c.T • B (δ,X (δ,a))) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      fderiv ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1))
        (w,p.2) (physicalBoozerPitch iota scale (p.1,w) • poloidalGenerator w,1) =
          physicalVacuumScale B X G ((p.1,w),p.2) • B (p.1,X (p.1,transverseSlice p.2 w)) := by
  let S := (transverseInclusion.comp (ContinuousLinearMap.fst ℝ Transverse ℝ)) +
    (ContinuousLinearMap.snd ℝ Transverse ℝ).smulRight (basisPhi : Vec3 ℝ)
  have hFluxCont : ContinuousAt (fun δ => diskPsi (scale δ) (transverseSlice 0 w)) 0 := by
    unfold diskPsi
    exact (hScale.mul continuousAt_const).div_const 2
  have hNear : ∀ᶠ δ in 𝓝 0, diskPsi (scale δ) (transverseSlice 0 w) < L :=
    hFluxCont.eventually (Iio_mem_nhds hFlux)
  have hLift : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (0,t)) (𝓝 0) := continuousAt_fst.tendsto
  filter_upwards [hLift.eventually hDisk,hLift.eventually hNear,hLift.eventually hDirection] with p hd hu hDir
  let a := transverseSlice p.2 w
  let c := evaluateDiskCoordinates a (scale p.1) 0 (fun ψ => iota (p.1,ψ)) (fun ψ => I (p.1,ψ))
    (fun ψ => G (p.1,ψ)) (fun a => beta (p.1,a)) (fun a => b (p.1,a))
  have hFluxEq : diskPsi (scale p.1) a = diskPsi (scale p.1) (transverseSlice 0 w) := by
    simp only [a,diskPsi,transverseSlice_coordinates,Matrix.cons_val_zero,Matrix.cons_val_one]
  have ha : diskPsi (scale p.1) a < L := by rwa [hFluxEq]
  have hPos := hd.positiveScale
  have ha' : diskPsi (scale p.1) a ∈ Icc 0 L := ⟨by unfold diskPsi; positivity,ha.le⟩
  obtain ⟨hX,hB,hLaw⟩ := hDir a ha
  have hT : c.T = physicalVacuumScale B X G ((p.1,w),p.2) := diskCoordinateScale_eq_of_currentFree hL hd ha' hB
  have hPush : S (physicalBoozerPitch iota scale (p.1,w) • poloidalGenerator w,1) = c.direction := by
    change transverseSlice 1 (physicalBoozerPitch iota scale (p.1,w) • poloidalGenerator w) = c.direction
    rw [transverseSlice_poloidalDirection (t := p.2)]
    have hRate : physicalBoozerPitch iota scale (p.1,w) = c.iota := by
      change iota (p.1,diskPsi (scale p.1) (transverseSlice 0 w)) = iota (p.1,diskPsi (scale p.1) a)
      rw [hFluxEq]
    rw [hRate]
    change ![-c.iota * c.v,c.iota * c.u,1] = ![-(c.iota-0)*c.v,(c.iota-0)*c.u,1]
    simp
  change fderiv ℝ ((fun a => X (p.1,a)) ∘ S) (w,p.2)
    (physicalBoozerPitch iota scale (p.1,w) • poloidalGenerator w,1) = _
  rw [(hX.hasFDerivAt.comp (w,p.2) S.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,hPush]
  exact hLaw.trans (congrArg (fun T : ℝ => T • B (p.1,X (p.1,a))) hT)

end GarrenBoozer.Vacuum
