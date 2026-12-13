import GarrenBoozer.Vacuum.AngularVacuumProfiles
import GarrenBoozer.Geometry.DiskDifferentials
import GarrenBoozer.NearAxis.DiskDerivativeTaylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry Matrix

private def diskPoloidalDirection (a : Vec3 ℝ) : Vec3 ℝ := ![-a 1,a 0,0]

private theorem disk_angularDualFrame (a : Vec3 ℝ) (B₀ : ℝ)
    {χ r : Vec3 ℝ → ℝ} (hB₀ : B₀ ≠ 0) (hq : a 0^2+a 1^2 ≠ 0)
    (hχ : DifferentiableAt ℝ χ a)
    (hPolar : ∀ᶠ z in 𝓝 a, z 0 = r z * Real.cos (χ z) ∧ z 1 = r z * Real.sin (χ z)) :
    let v : Fin 3 → Vec3 ℝ := ![(B₀*(a 0^2+a 1^2))⁻¹ • ![a 0,a 1,0],diskPoloidalDirection a,basisPhi]
    ∀ i j, fderiv ℝ (boozerCoordinateFunctions (diskPsi B₀) (localBoozerTheta 0 χ) (fun a => a 2) i)
      a (v j) = if i = j then 1 else 0 := by
  intro v i j
  fin_cases i <;> fin_cases j <;>
    simp [v,boozerCoordinateFunctions,fderiv_diskPsi,fderiv_diskPhi,
      fderiv_localBoozerTheta _ _ _ hχ hq hPolar,diskPoloidalDirection,basisPhi] <;>
    field_simp [hB₀,hq] <;> ring_nf <;> simp

/-- The angular β derivatives may be computed directly in regular disk
coordinates using the exact local polar lift from the physical chart. -/
theorem vacuum_disk_beta_angular_derivatives {B X : Vec3 ℝ → Vec3 ℝ}
    {I G : ℝ → ℝ} {beta χ r : Vec3 ℝ → ℝ} {a : Vec3 ℝ} {B₀ : ℝ}
    (hB₀ : B₀ ≠ 0) (hq : a 0^2+a 1^2 ≠ 0)
    (hB : DifferentiableAt ℝ B (X a)) (hX : ContDiffAt ℝ 2 X a) (hCurrent : curl B (X a) = 0)
    (hChi : ContDiffAt ℝ 2 χ a)
    (hPolar : ∀ᶠ z in 𝓝 a, z 0 = r z * Real.cos (χ z) ∧ z 1 = r z * Real.sin (χ z))
    (hBeta : DifferentiableAt ℝ beta a)
    (hI : DifferentiableAt ℝ I (diskPsi B₀ a)) (hG : DifferentiableAt ℝ G (diskPsi B₀ a))
    (hCov : pullbackDual B X =ᶠ[𝓝 a]
      boozerOneForm (diskPsi B₀) (localBoozerTheta 0 χ) (fun p => p 2) beta I G) :
    fderiv ℝ beta a ![-a 1,a 0,0] = deriv I (diskPsi B₀ a) ∧
      fderiv ℝ beta a basisPhi = deriv G (diskPsi B₀ a) := by
  have hClosure := boozerOneForm_closed_of_vacuum hB hX hCurrent (hCov.mono fun _ h v => congrFun h v)
  let v : Fin 3 → Vec3 ℝ := ![(B₀*(a 0^2+a 1^2))⁻¹ • ![a 0,a 1,0],diskPoloidalDirection a,basisPhi]
  have h := beta_angular_derivatives v (contDiff_diskPsi B₀).contDiffAt (contDiffAt_localBoozerTheta hChi 0)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt)
    hBeta hI hG (disk_angularDualFrame a B₀ hB₀ hq (hChi.differentiableAt (by norm_num)) hPolar) hClosure
  simpa [v,diskPoloidalDirection] using h

/-- Ordinary polar disk positions above the axis at a positive flux. -/
noncomputable def polarDiskPosition (B₀ ψ θ φ : ℝ) : Vec3 ℝ :=
  let r := Real.sqrt (2*ψ/B₀)
  ![r*Real.cos θ,r*Real.sin θ,φ]

theorem diskPsi_polarDiskPosition {B₀ ψ θ φ : ℝ} (hB₀ : 0 < B₀) (hψ : 0 ≤ ψ) :
    diskPsi B₀ (polarDiskPosition B₀ ψ θ φ) = ψ := by
  let r := Real.sqrt (2*ψ/B₀)
  have hR : r^2 = 2*ψ/B₀ := Real.sq_sqrt (by positivity)
  change B₀*((r*Real.cos θ)^2+(r*Real.sin θ)^2)/2 = ψ
  have h : (r*Real.cos θ)^2+(r*Real.sin θ)^2 = r^2 := by
    linear_combination r^2 * Real.sin_sq_add_cos_sq θ
  rw [h,hR]
  field_simp

private theorem hasDerivAt_polarDiskPosition_theta (B₀ ψ θ φ : ℝ) :
    HasDerivAt (fun θ : ℝ => polarDiskPosition B₀ ψ θ φ)
      (diskPoloidalDirection (polarDiskPosition B₀ ψ θ φ)) θ := by
  rw [hasDerivAt_pi]
  intro i
  let r := Real.sqrt (2*ψ/B₀)
  fin_cases i
  · simpa [polarDiskPosition,diskPoloidalDirection,r,mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
  · simpa [polarDiskPosition,diskPoloidalDirection,r] using (Real.hasDerivAt_sin θ).const_mul r
  · simpa [polarDiskPosition,diskPoloidalDirection,r] using hasDerivAt_const θ φ

private theorem hasDerivAt_polarDiskPosition_phi (B₀ ψ θ φ : ℝ) :
    HasDerivAt (fun φ : ℝ => polarDiskPosition B₀ ψ θ φ) basisPhi φ := by
  rw [hasDerivAt_pi]
  intro i
  let r := Real.sqrt (2*ψ/B₀)
  fin_cases i
  · simpa [polarDiskPosition,basisPhi,r] using hasDerivAt_const φ (r*Real.cos θ)
  · simpa [polarDiskPosition,basisPhi,r] using hasDerivAt_const φ (r*Real.sin θ)
  · change HasDerivAt (fun t : ℝ => t) (basisPhi (2 : Fin 3)) φ
    change HasDerivAt (fun t : ℝ => t) 1 φ
    exact hasDerivAt_id φ

/-- Current-free disk charts give flux-only vacuum coefficients throughout
the punctured flux interval. The poloidal and toroidal periods are applied
to explicit curves in the regular disk. -/
theorem vacuum_Boozer_profiles_of_exact_disk {B X : Vec3 ℝ → Vec3 ℝ}
    {I G : ℝ → ℝ} {beta : Vec3 ℝ → ℝ} {B₀ L : ℝ} (hB₀ : 0 < B₀)
    (hI : ContinuousOn I (Icc 0 L)) (hG : ContinuousOn G (Icc 0 L))
    (hID : DifferentiableOn ℝ I (Ioo 0 L)) (hGD : DifferentiableOn ℝ G (Ioo 0 L))
    (hI0 : I 0 = 0)
    (hPer : ∀ u v : ℝ, Function.Periodic (fun φ => beta ![u,v,φ]) (2*Real.pi))
    (hGeom : ∀ ψ ∈ Ioo 0 L, ∀ θ φ,
      let a := polarDiskPosition B₀ ψ θ φ
      DifferentiableAt ℝ B (X a) ∧ ContDiffAt ℝ 2 X a ∧ curl B (X a) = 0 ∧ DifferentiableAt ℝ beta a ∧
      ∃ χ r : Vec3 ℝ → ℝ, ContDiffAt ℝ 2 χ a ∧
        (∀ᶠ z in 𝓝 a, z 0 = r z * Real.cos (χ z) ∧ z 1 = r z * Real.sin (χ z)) ∧
        pullbackDual B X =ᶠ[𝓝 a] boozerOneForm (diskPsi B₀) (localBoozerTheta 0 χ) (fun p => p 2) beta I G) :
    (∀ ψ ∈ Icc 0 L, I ψ = 0 ∧ G ψ = G 0) ∧
    ∀ ψ ∈ Ioo 0 L, ∀ θ φ, beta (polarDiskPosition B₀ ψ θ φ) = beta (polarDiskPosition B₀ ψ 0 0) := by
  let b := fun ψ θ φ => beta (polarDiskPosition B₀ ψ θ φ)
  have hTheta (ψ : ℝ) (_ : ψ ∈ Ioo 0 L) (φ : ℝ) :
      Function.Periodic (fun θ => b ψ θ φ) (2*Real.pi) := by
    intro θ
    simp [b,polarDiskPosition,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hPhi (ψ : ℝ) (_ : ψ ∈ Ioo 0 L) (θ : ℝ) :
      Function.Periodic (fun φ => b ψ θ φ) (2*Real.pi) :=
    hPer (Real.sqrt (2*ψ/B₀)*Real.cos θ) (Real.sqrt (2*ψ/B₀)*Real.sin θ)
  have hAngular (ψ : ℝ) (hψ : ψ ∈ Ioo 0 L) (θ φ : ℝ) :
      HasDerivAt (fun t => b ψ t φ) (deriv I ψ) θ ∧ HasDerivAt (fun t => b ψ θ t) (deriv G ψ) φ := by
    let a := polarDiskPosition B₀ ψ θ φ
    obtain ⟨hB,hX,hc,hBeta,χ,r,hChi,hPolar,hCov⟩ := hGeom ψ hψ θ φ
    have hFlux : diskPsi B₀ a = ψ := diskPsi_polarDiskPosition hB₀ hψ.1.le
    have hq : a 0^2+a 1^2 ≠ 0 := by
      intro h
      have hVoid : diskPsi B₀ a = 0 := by
        unfold diskPsi
        rw [h,mul_zero,zero_div]
      exact hψ.1.ne' (hFlux.symm.trans hVoid)
    have hDI : DifferentiableAt ℝ I (diskPsi B₀ a) := hFlux ▸
      (hID ψ hψ).differentiableAt (isOpen_Ioo.mem_nhds hψ)
    have hDG : DifferentiableAt ℝ G (diskPsi B₀ a) := hFlux ▸
      (hGD ψ hψ).differentiableAt (isOpen_Ioo.mem_nhds hψ)
    have hDer := vacuum_disk_beta_angular_derivatives hB₀.ne' hq hB hX hc hChi hPolar hBeta hDI hDG hCov
    rw [hFlux] at hDer
    have hθ := hBeta.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polarDiskPosition_theta B₀ ψ θ φ)
    have hφ := hBeta.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_polarDiskPosition_phi B₀ ψ θ φ)
    have h1 : fderiv ℝ beta a (diskPoloidalDirection a) = deriv I ψ := hDer.1
    have h2 : fderiv ℝ beta a basisPhi = deriv G ψ := hDer.2
    exact ⟨h1 ▸ hθ,h2 ▸ hφ⟩
  exact vacuumBoozer_profiles_of_periodic_closure (by positivity) (by positivity)
    hI hG hID hGD hI0 hTheta hPhi (fun ψ hψ θ φ => (hAngular ψ hψ θ φ).1)
    (fun ψ hψ θ φ => (hAngular ψ hψ θ φ).2)

/-- Every regular disk point at the given flux is covered by the explicit
angular parametrization. The complex argument is used only pointwise. -/
theorem polarDiskPosition_exists {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (a : Vec3 ℝ) :
    ∃ θ : ℝ, polarDiskPosition B₀ (diskPsi B₀ a) θ (a 2) = a := by
  let z : ℂ := ⟨a 0,a 1⟩
  refine ⟨Complex.arg z,?_⟩
  have hR : Real.sqrt (2*diskPsi B₀ a/B₀) = ‖z‖ := by
    rw [Complex.norm_def]
    congr 1
    unfold diskPsi
    change 2*(B₀*(a 0^2+a 1^2)/2)/B₀ = a 0*a 0+a 1*a 1
    field_simp
  ext i
  fin_cases i
  · change Real.sqrt (2*diskPsi B₀ a/B₀)*Real.cos (Complex.arg z) = a 0
    rw [hR,Complex.norm_mul_cos_arg]
  · change Real.sqrt (2*diskPsi B₀ a/B₀)*Real.sin (Complex.arg z) = a 1
    rw [hR,Complex.norm_mul_sin_arg]
  · rfl

/-- The flux-only vacuum covariant form at an arbitrary off-axis regular
disk point, using those same original transverse labels at angle zero. -/
theorem vacuum_covariant_of_disk_profiles {B X : Vec3 ℝ → Vec3 ℝ}
    {I G : ℝ → ℝ} {beta χ : Vec3 ℝ → ℝ} {B₀ L : ℝ} (hB₀ : B₀ ≠ 0)
    {a : Vec3 ℝ} (hψ : diskPsi B₀ a ∈ Ioo 0 L)
    (hProfiles : (∀ ψ ∈ Icc 0 L, I ψ = 0 ∧ G ψ = G 0) ∧
      ∀ ψ ∈ Ioo 0 L, ∀ θ φ, beta (polarDiskPosition B₀ ψ θ φ) = beta (polarDiskPosition B₀ ψ 0 0))
    (hCov : ∀ v : Vec3 ℝ, pullbackDual B X a v =
      boozerOneForm (diskPsi B₀) (localBoozerTheta 0 χ) (fun p => p 2) beta I G a v) :
    ∀ v : Vec3 ℝ, B (X a) ⬝ᵥ fderiv ℝ X a v =
      beta ![a 0,a 1,0] * fderiv ℝ (diskPsi B₀) a v + G 0 * v 2 := by
  let ψ := diskPsi B₀ a
  obtain ⟨θ,hA⟩ := polarDiskPosition_exists hB₀ a
  have hA₀ : polarDiskPosition B₀ ψ θ 0 = ![a 0,a 1,0] := by
    ext i
    fin_cases i
    · exact congrFun hA (0 : Fin 3)
    · exact congrFun hA (1 : Fin 3)
    · rfl
  have hBeta : beta a = beta ![a 0,a 1,0] := by
    rw [← hA₀]
    calc
      beta a = beta (polarDiskPosition B₀ ψ 0 0) := hA ▸ hProfiles.2 ψ hψ θ (a 2)
      _ = beta (polarDiskPosition B₀ ψ θ 0) := (hProfiles.2 ψ hψ θ 0).symm
  have hIG := hProfiles.1 ψ ⟨hψ.1.le,hψ.2.le⟩
  intro v
  have h := hCov v
  change B (X a) ⬝ᵥ fderiv ℝ X a v = _ at h
  rw [boozerOneForm,fderiv_diskPhi,show I (diskPsi B₀ a) = 0 from hIG.1,
    show G (diskPsi B₀ a) = G 0 from hIG.2,hBeta,zero_mul,zero_add] at h
  simpa only [add_comm] using h

/-- Continuity across the magnetic axis extends the off-axis covariant
vacuum law. No flux derivative of β at the axis is used. -/
theorem vacuum_covariant_at_axis_of_offAxis {B X : Vec3 ℝ → Vec3 ℝ}
    {beta : Vec3 ℝ → ℝ} {B₀ G φ : ℝ} {v : Vec3 ℝ}
    (hB : ContinuousAt B (X ![0,0,φ])) (hX : ContDiffAt ℝ 1 X ![0,0,φ])
    (hBeta : ContinuousAt beta ![0,0,0])
    (hOff : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let a : Vec3 ℝ := ![r,0,φ]
      B (X a) ⬝ᵥ fderiv ℝ X a v = beta ![r,0,0] * fderiv ℝ (diskPsi B₀) a v + G * v 2) :
    B (X ![0,0,φ]) ⬝ᵥ fderiv ℝ X ![0,0,φ] v = G * v 2 := by
  let path := fun r : ℝ => (![r,0,φ] : Vec3 ℝ)
  let sectionPath := fun r : ℝ => (![r,0,0] : Vec3 ℝ)
  let f := fun r : ℝ => B (X (path r)) ⬝ᵥ fderiv ℝ X (path r) v
  let g := fun r : ℝ => beta (sectionPath r) * (B₀ * (r * v 0)) + G * v 2
  have hPath : Continuous path := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [path] <;> fun_prop
  have hSec : Continuous sectionPath := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [sectionPath] <;> fun_prop
  have hBX : ContinuousAt (fun a => B (X a)) (path 0) := hB.comp hX.continuousAt
  have hB' : ContinuousAt (fun r : ℝ => B (X (path r))) 0 :=
    ContinuousAt.comp (f := path) hBX hPath.continuousAt
  have hDX : ContinuousAt (fderiv ℝ X) (path 0) :=
    (hX.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
  have hD : ContinuousAt (fun r : ℝ => fderiv ℝ X (path r) v) 0 :=
    (ContinuousAt.comp (f := path) hDX hPath.continuousAt).clm_apply continuousAt_const
  have hF : ContinuousAt f 0 := by
    simp only [f,dotProduct,Fin.sum_univ_three]
    have hF₁ (i : Fin 3) := (continuous_apply i).continuousAt.comp hB'
    have hF₂ (i : Fin 3) := (continuous_apply i).continuousAt.comp hD
    exact (((hF₁ 0).mul (hF₂ 0)).add ((hF₁ 1).mul (hF₂ 1))).add ((hF₁ 2).mul (hF₂ 2))
  have hBsec : ContinuousAt beta (sectionPath 0) := hBeta
  have hG : ContinuousAt g 0 :=
    (((ContinuousAt.comp (f := sectionPath) hBsec hSec.continuousAt).mul
      (continuousAt_const.mul (continuousAt_id.mul continuousAt_const))).add
      continuousAt_const)
  have hEq : f =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [hOff] with r hr
    change B (X (path r)) ⬝ᵥ fderiv ℝ X (path r) v = _ at hr
    change B (X (path r)) ⬝ᵥ fderiv ℝ X (path r) v = _
    rw [hr,fderiv_diskPsi]
    simp [sectionPath,g]
  have hLimit := tendsto_nhds_unique_of_eventuallyEq
    hF.continuousWithinAt hG.continuousWithinAt hEq
  simpa [f,g,path,sectionPath] using hLimit

/-- The angular covariant row on the punctured disk determines the axis
current by continuity from positive flux. Only one-sided continuity of
the flux profile at the axis is needed. -/
theorem axisCurrent_zero_of_exact_disk_form {B X : Vec3 ℝ → Vec3 ℝ}
    {I G : ℝ → ℝ} {beta : Vec3 ℝ → ℝ} {B₀ L : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L)
    (hI : ContinuousOn I (Icc 0 L))
    (hX : ContDiffAt ℝ 1 X ![0,0,0]) (hB : ContinuousAt B (X ![0,0,0]))
    (hCov : ∀ a : Vec3 ℝ, diskPsi B₀ a ∈ Ioo 0 L →
      ∃ χ r : Vec3 ℝ → ℝ, DifferentiableAt ℝ χ a ∧
        (∀ᶠ z in 𝓝 a, z 0 = r z * Real.cos (χ z) ∧ z 1 = r z * Real.sin (χ z)) ∧
        pullbackDual B X a = boozerOneForm (diskPsi B₀) (localBoozerTheta 0 χ) (fun p => p 2) beta I G a) :
    I 0 = 0 := by
  let path := fun r : ℝ => (![r,0,0] : Vec3 ℝ)
  let flux := fun r : ℝ => diskPsi B₀ (path r)
  let f := fun r : ℝ => B (X (path r)) ⬝ᵥ fderiv ℝ X (path r) (diskPoloidalDirection (path r))
  let g := I ∘ flux
  have hPath : Continuous path := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [path] <;> fun_prop
  have hV : Continuous (fun r => diskPoloidalDirection (path r)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [diskPoloidalDirection,path] <;> fun_prop
  have hBX : ContinuousAt (fun a => B (X a)) (path 0) := hB.comp hX.continuousAt
  have hB' : ContinuousAt (fun r : ℝ => B (X (path r))) 0 :=
    ContinuousAt.comp (f := path) hBX hPath.continuousAt
  have hDX : ContinuousAt (fderiv ℝ X) (path 0) := hX.continuousAt_fderiv (by norm_num)
  have hD := (ContinuousAt.comp (f := path) hDX (x := (0 : ℝ)) hPath.continuousAt).clm_apply
    hV.continuousAt
  have hF : ContinuousAt f 0 := by
    simp only [f,dotProduct,Fin.sum_univ_three]
    have hF₁ (i : Fin 3) := (continuous_apply i).continuousAt.comp hB'
    have hF₂ (i : Fin 3) := (continuous_apply i).continuousAt.comp hD
    exact (((hF₁ 0).mul (hF₂ 0)).add ((hF₁ 1).mul (hF₂ 1))).add ((hF₁ 2).mul (hF₂ 2))
  have hFlux : Continuous flux := (contDiff_diskPsi B₀).continuous.comp hPath
  have hFluxZero : flux 0 = 0 := by simp [flux,path,diskPsi]
  have hFluxLt : flux 0 < L := by rwa [hFluxZero]
  have hSmall : ∀ᶠ r : ℝ in 𝓝 0, flux r < L := hFlux.continuousAt.eventually (Iio_mem_nhds hFluxLt)
  have hStrip : ∀ᶠ r : ℝ in 𝓝[>] 0, flux r ∈ Ioo 0 L := by
    filter_upwards [self_mem_nhdsWithin,hSmall.filter_mono nhdsWithin_le_nhds] with r hr hsmall
    change 0 < r at hr
    have hPos : 0 < flux r := by
      change 0 < B₀ * (r^2+0^2) / 2
      positivity
    exact ⟨hPos,hsmall⟩
  have hFluxT : Tendsto flux (𝓝[>] 0) (𝓝[Icc 0 L] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,hStrip.mono (fun _ hr => ⟨hr.1.le,hr.2.le⟩)⟩
    have hCont : Tendsto flux (𝓝[>] (0 : ℝ)) (𝓝 (flux 0)) :=
      hFlux.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [hFluxZero] using hCont
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (I 0)) := (hI 0 ⟨le_rfl,hL.le⟩).tendsto.comp hFluxT
  have hEq : f =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [hStrip,self_mem_nhdsWithin] with r hr hp
    let a := path r
    obtain ⟨χ,radius,hχ,hPolar,hForm⟩ := hCov a hr
    have hR : r ≠ 0 := ne_of_gt (show 0 < r from hp)
    have hq : a 0^2+a 1^2 ≠ 0 := by simpa [a,path] using pow_ne_zero 2 hR
    change pullbackDual B X a (diskPoloidalDirection a) = I (diskPsi B₀ a)
    rw [hForm,boozerOneForm,fderiv_diskPsi,fderiv_diskPhi,
      fderiv_localBoozerTheta _ _ _ hχ hq hPolar]
    simp [diskPoloidalDirection,a,path,hR,pow_two]
  have hE := tendsto_nhds_unique_of_eventuallyEq hF.continuousWithinAt hg hEq
  have hZero : diskPoloidalDirection (path 0) = 0 := by
    ext i
    fin_cases i <;> simp [diskPoloidalDirection,path]
  simpa only [f,hZero,map_zero,dotProduct_zero] using hE.symm

/-- The exact current-free field and covariant Boozer representations on
the original disk give its ungauged vacuum row at every point of the tube,
including the axis. The flux-dependent current is supplied at the axis by
the regular-covector condition. -/
theorem vacuum_covariant_of_exact_disk {B X : Vec3 ℝ → Vec3 ℝ}
    {I G : ℝ → ℝ} {beta : Vec3 ℝ → ℝ} {B₀ L : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L)
    (hI : ContinuousOn I (Icc 0 L)) (hG : ContinuousOn G (Icc 0 L))
    (hID : DifferentiableOn ℝ I (Ioo 0 L)) (hGD : DifferentiableOn ℝ G (Ioo 0 L))
    (hI0 : I 0 = 0)
    (hPer : ∀ u v : ℝ, Function.Periodic (fun t => beta ![u,v,t]) (2*Real.pi))
    (hGeom : ∀ a : Vec3 ℝ, diskPsi B₀ a ∈ Ioo 0 L →
      DifferentiableAt ℝ B (X a) ∧ ContDiffAt ℝ 2 X a ∧ curl B (X a) = 0 ∧ DifferentiableAt ℝ beta a ∧
      ∃ χ r : Vec3 ℝ → ℝ, ContDiffAt ℝ 2 χ a ∧
        (∀ᶠ z in 𝓝 a, z 0 = r z * Real.cos (χ z) ∧ z 1 = r z * Real.sin (χ z)) ∧
        pullbackDual B X =ᶠ[𝓝 a] boozerOneForm (diskPsi B₀) (localBoozerTheta 0 χ) (fun p => p 2) beta I G)
    (hBaxis : ∀ t : ℝ, ContinuousAt B (X ![0,0,t]))
    (hXaxis : ∀ t : ℝ, ContDiffAt ℝ 1 X ![0,0,t]) (hBetaAxis : ContinuousAt beta ![0,0,0]) :
    ∀ a : Vec3 ℝ, diskPsi B₀ a < L → ∀ v : Vec3 ℝ,
      B (X a) ⬝ᵥ fderiv ℝ X a v = beta ![a 0,a 1,0] * fderiv ℝ (diskPsi B₀) a v + G 0 * v 2 := by
  have hProfiles := vacuum_Boozer_profiles_of_exact_disk hB₀ hI hG hID hGD hI0 hPer
    (fun ψ hψ θ φ => hGeom _ (by rwa [diskPsi_polarDiskPosition hB₀ hψ.1.le]))
  have hOff (a : Vec3 ℝ) (ha : diskPsi B₀ a ∈ Ioo 0 L) (v : Vec3 ℝ) :
      B (X a) ⬝ᵥ fderiv ℝ X a v = beta ![a 0,a 1,0] * fderiv ℝ (diskPsi B₀) a v + G 0 * v 2 := by
    obtain ⟨_,_,_,_,χ,_,_,_,hForm⟩ := hGeom a ha
    exact vacuum_covariant_of_disk_profiles hB₀.ne' ha hProfiles
      (fun u => congrFun hForm.self_of_nhds u) v
  intro a ha v
  have hNonnegative : 0 ≤ diskPsi B₀ a := by unfold diskPsi; positivity
  rcases hNonnegative.eq_or_lt with hz | hp
  · have hSquare : a 0 ^ 2 + a 1 ^ 2 = 0 := by
      unfold diskPsi at hz
      have hmul : B₀ * (a 0^2+a 1^2) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hB₀.ne'
    have hu : a 0 = 0 := by nlinarith [sq_nonneg (a 1)]
    have hw : a 1 = 0 := by nlinarith [sq_nonneg (a 0)]
    let t := a 2
    have hAxis : a = ![0,0,t] := by ext i; fin_cases i <;> simp [hu,hw,t]
    have hStrip : ∀ᶠ r : ℝ in 𝓝[>] 0, diskPsi B₀ (![r,0,t] : Vec3 ℝ) ∈ Ioo 0 L := by
      have hSmall : ∀ᶠ r : ℝ in 𝓝 0, B₀ * r^2 / 2 < L :=
        (show ContinuousAt (fun r : ℝ => B₀ * r^2 / 2) 0 by fun_prop).eventually
          (Iio_mem_nhds (by simpa using hL))
      filter_upwards [self_mem_nhdsWithin,hSmall.filter_mono nhdsWithin_le_nhds] with r hr hR
      change 0 < r at hr
      change B₀*(r^2+0^2)/2 ∈ Ioo 0 L
      simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0),add_zero]
      exact ⟨by positivity,hR⟩
    have hLimit : B (X ![0,0,t]) ⬝ᵥ fderiv ℝ X ![0,0,t] v = G 0 * v 2 :=
      vacuum_covariant_at_axis_of_offAxis (B₀ := B₀) (hBaxis t) (hXaxis t) hBetaAxis
        (hStrip.mono (fun r hr => hOff ![r,0,t] hr v))
    rw [hAxis,hLimit,fderiv_diskPsi]
    simp
  · exact hOff a ⟨hp,ha⟩ v

/-- The disk-profile reduction commutes with taking a parameter
neighborhood. Its conclusion is the covariant-row interface used in the
original-coordinate vacuum bounds. -/
theorem vacuum_covariant_family_of_exact_disk {B X : ℝ × Vec3 ℝ → Vec3 ℝ}
    {I G : ℝ × ℝ → ℝ} {beta : ℝ × Vec3 ℝ → ℝ} {scale : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hFamily : ∀ᶠ δ in 𝓝 0,
      let Bδ := fun a => B (δ,a)
      let Xδ := fun a => X (δ,a)
      let Iδ := fun ψ => I (δ,ψ)
      let Gδ := fun ψ => G (δ,ψ)
      let betaδ := fun a => beta (δ,a)
      0 < scale δ ∧ ContinuousOn Iδ (Icc 0 L) ∧ ContinuousOn Gδ (Icc 0 L) ∧
      DifferentiableOn ℝ Iδ (Ioo 0 L) ∧ DifferentiableOn ℝ Gδ (Ioo 0 L) ∧ Iδ 0 = 0 ∧
      (∀ u v : ℝ, Function.Periodic (fun t => betaδ ![u,v,t]) (2*Real.pi)) ∧
      (∀ a : Vec3 ℝ, diskPsi (scale δ) a ∈ Ioo 0 L →
        DifferentiableAt ℝ Bδ (Xδ a) ∧ ContDiffAt ℝ 2 Xδ a ∧ curl Bδ (Xδ a) = 0 ∧ DifferentiableAt ℝ betaδ a ∧
        ∃ χ r : Vec3 ℝ → ℝ, ContDiffAt ℝ 2 χ a ∧
          (∀ᶠ z in 𝓝 a, z 0 = r z * Real.cos (χ z) ∧ z 1 = r z * Real.sin (χ z)) ∧
          pullbackDual Bδ Xδ =ᶠ[𝓝 a]
            boozerOneForm (diskPsi (scale δ)) (localBoozerTheta 0 χ) (fun p => p 2) betaδ Iδ Gδ) ∧
      (∀ t : ℝ, ContinuousAt Bδ (Xδ ![0,0,t])) ∧ (∀ t : ℝ, ContDiffAt ℝ 1 Xδ ![0,0,t]) ∧
      ContinuousAt betaδ ![0,0,0]) :
    ∀ᶠ δ in 𝓝 0, ∀ a : Vec3 ℝ, diskPsi (scale δ) a < L → ∀ v : Vec3 ℝ,
      B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun a => X (δ,a)) a v =
        beta (δ,![a 0,a 1,0]) * fderiv ℝ (diskPsi (scale δ)) a v + G (δ,0) * v 2 := by
  filter_upwards [hFamily] with δ hδ
  obtain ⟨hScale,hI,hG,hID,hGD,hI0,hPer,hGeom,hBaxis,hXaxis,hBetaAxis⟩ := hδ
  exact vacuum_covariant_of_exact_disk hScale hL hI hG hID hGD hI0 hPer hGeom hBaxis hXaxis hBetaAxis

/-- Original current-free disk data on a positive flux interval at a fixed
family parameter. The profiles are the original covariant profiles of the
chart, with no prescribed axis current and no flux-only simplification. -/
structure CurrentFreeBoozerDiskAt (B X : Vec3 ℝ → Vec3 ℝ) (I G : ℝ → ℝ)
    (beta : Vec3 ℝ → ℝ) (scale L : ℝ) : Prop where
  positiveScale : 0 < scale
  currentContinuous : ContinuousOn I (Icc 0 L)
  toroidalContinuous : ContinuousOn G (Icc 0 L)
  currentDifferentiable : DifferentiableOn ℝ I (Ioo 0 L)
  toroidalDifferentiable : DifferentiableOn ℝ G (Ioo 0 L)
  betaPeriodic : ∀ u v : ℝ, Function.Periodic (fun t => beta ![u,v,t]) (2*Real.pi)
  diskGeometry : ∀ a : Vec3 ℝ, diskPsi scale a ∈ Ioo 0 L →
    DifferentiableAt ℝ B (X a) ∧ ContDiffAt ℝ 2 X a ∧ curl B (X a) = 0 ∧ DifferentiableAt ℝ beta a ∧
    ∃ χ r : Vec3 ℝ → ℝ, ContDiffAt ℝ 2 χ a ∧
      (∀ᶠ z in 𝓝 a, z 0 = r z * Real.cos (χ z) ∧ z 1 = r z * Real.sin (χ z)) ∧
      pullbackDual B X =ᶠ[𝓝 a] boozerOneForm (diskPsi scale) (localBoozerTheta 0 χ) (fun p => p 2) beta I G
  axisField : ∀ t : ℝ, ContinuousAt B (X ![0,0,t])
  axisChart : ∀ t : ℝ, ContDiffAt ℝ 1 X ![0,0,t]
  axisBeta : ContinuousAt beta ![0,0,0]

theorem CurrentFreeBoozerDiskAt.axisCurrent_zero {B X : Vec3 ℝ → Vec3 ℝ}
    {I G : ℝ → ℝ} {beta : Vec3 ℝ → ℝ} {scale L : ℝ} (hL : 0 < L)
    (h : CurrentFreeBoozerDiskAt B X I G beta scale L) : I 0 = 0 := by
  apply axisCurrent_zero_of_exact_disk_form h.positiveScale hL h.currentContinuous (h.axisChart 0) (h.axisField 0)
  intro a ha
  obtain ⟨_,_,_,_,χ,r,hChi,hPolar,hCov⟩ := h.diskGeometry a ha
  exact ⟨χ,r,hChi.differentiableAt (by norm_num),hPolar,hCov.self_of_nhds⟩

theorem CurrentFreeBoozerDiskAt.covariantRow {B X : Vec3 ℝ → Vec3 ℝ}
    {I G : ℝ → ℝ} {beta : Vec3 ℝ → ℝ} {scale L : ℝ} (hL : 0 < L)
    (h : CurrentFreeBoozerDiskAt B X I G beta scale L) :
    ∀ a : Vec3 ℝ, diskPsi scale a < L → ∀ v : Vec3 ℝ,
      B (X a) ⬝ᵥ fderiv ℝ X a v = beta ![a 0,a 1,0] * fderiv ℝ (diskPsi scale) a v + G 0 * v 2 :=
  vacuum_covariant_of_exact_disk h.positiveScale hL h.currentContinuous h.toroidalContinuous
    h.currentDifferentiable h.toroidalDifferentiable (h.axisCurrent_zero hL) h.betaPeriodic
    h.diskGeometry h.axisField h.axisChart h.axisBeta

open NearAxis in
/-- Specialization on the fixed original disk labels gives precisely the
row needed by `vacuum_bounds_of_QAReference_periodicCartesianBoozer`. -/
theorem vacuum_covariant_family_on_original_slices {B X : ℝ × Vec3 ℝ → Vec3 ℝ}
    {G : ℝ → ℝ} {beta : ℝ × Vec3 ℝ → ℝ} {scale : ℝ → ℝ} {L : ℝ} {s : Set Transverse}
    (hScale : ContinuousAt scale 0)
    (hDisk : ∀ w ∈ s, diskPsi (scale 0) (transverseSlice 0 w) < L)
    (hCov : ∀ᶠ δ in 𝓝 0, ∀ a : Vec3 ℝ, diskPsi (scale δ) a < L → ∀ v : Vec3 ℝ,
      B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun a => X (δ,a)) a v =
        beta (δ,![a 0,a 1,0]) * fderiv ℝ (diskPsi (scale δ)) a v + G δ * v 2) :
    ∀ w ∈ s, ∀ t : ℝ, ∀ᶠ δ in 𝓝 0, ∀ v : Vec3 ℝ,
      let a := transverseSlice t w
      B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a v =
        beta (δ,transverseSlice 0 w) * fderiv ℝ (diskPsi (scale δ)) a v + G δ * v 2 := by
  intro w hw t
  let a := transverseSlice t w
  have hFlux : ∀ δ : ℝ, diskPsi (scale δ) a = diskPsi (scale δ) (transverseSlice 0 w) := by
    intro δ
    simp only [diskPsi,a,transverseSlice_coordinates,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hC : ContinuousAt (fun δ => diskPsi (scale δ) (transverseSlice 0 w)) 0 := by
    unfold diskPsi
    exact (hScale.mul continuousAt_const).div_const 2
  have hNear : ∀ᶠ δ in 𝓝 0, diskPsi (scale δ) (transverseSlice 0 w) < L :=
    hC.eventually (Iio_mem_nhds (hDisk w hw))
  filter_upwards [hCov,hNear] with δ hδ hL v
  have h := hδ a ((hFlux δ).symm ▸ hL) v
  have hSlice : (![a 0,a 1,0] : Vec3 ℝ) = transverseSlice 0 w := by
    simp [a,transverseSlice_coordinates]
  rwa [hSlice] at h

end GarrenBoozer.Vacuum
