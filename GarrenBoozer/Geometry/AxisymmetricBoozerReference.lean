import GarrenBoozer.Vacuum.ToroidalPeriodNormalization
import GarrenBoozer.Vacuum.PeriodicAngle
import GarrenBoozer.NearAxis.RadialPitch
import GarrenBoozer.NearAxis.FrenetSliceRegularity
import GarrenBoozer.NearAxis.FrenetFromCurve

open Filter Topology Set Matrix

namespace GarrenBoozer.Geometry

open NearAxis

/-- The generator of ordinary Cartesian rotation about the vertical axis. -/
def toroidalRotationVector (q : Vec3 ℝ) : Vec3 ℝ := ![-q 1,q 0,0]

/-- Cartesian rotation about the vertical axis through the given angle. -/
noncomputable def toroidalRotation (t : ℝ) (q : Vec3 ℝ) : Vec3 ℝ :=
  ![Real.cos t*q 0-Real.sin t*q 1,Real.sin t*q 0+Real.cos t*q 1,q 2]

noncomputable section

private def transverseDirection (i : Fin 2) : Transverse × ℝ := (transverseBasis i,0)

private def angularDirection : Transverse × ℝ := (0,1)

/-- The two transverse derivative rows of a pair of physical scalar
invariants have this determinant in the original disk coordinates. -/
def transverseInvariantDet (A C : (Transverse × ℝ) →L[ℝ] ℝ) : ℝ :=
  A (transverseDirection 0)*C (transverseDirection 1) -
    A (transverseDirection 1)*C (transverseDirection 0)

private theorem transversePair_expansion (v : Transverse × ℝ) :
    v = v.1 0 • transverseDirection 0 + v.1 1 • transverseDirection 1 +
      v.2 • angularDirection := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [transverseDirection,angularDirection,transverseBasis]
  · simp [transverseDirection,angularDirection]

private theorem invariant_kernel_toroidal
    {A C : (Transverse × ℝ) →L[ℝ] ℝ} (hDet : transverseInvariantDet A C ≠ 0)
    (hA : A angularDirection = 0) (hC : C angularDirection = 0)
    {v : Transverse × ℝ} (hvA : A v = 0) (hvC : C v = 0) :
    v = v.2 • angularDirection := by
  have hA' : v.1 0 * A (transverseDirection 0) + v.1 1 * A (transverseDirection 1) = 0 := by
    convert hvA using 1
    have h := congrArg A (transversePair_expansion v)
    simpa [map_add,map_smul,hA] using h.symm
  have hC' : v.1 0 * C (transverseDirection 0) + v.1 1 * C (transverseDirection 1) = 0 := by
    convert hvC using 1
    have h := congrArg C (transversePair_expansion v)
    simpa [map_add,map_smul,hC] using h.symm
  have h0 : transverseInvariantDet A C * v.1 0 = 0 := by
    unfold transverseInvariantDet
    linear_combination C (transverseDirection 1)*hA' - A (transverseDirection 1)*hC'
  have h1 : transverseInvariantDet A C * v.1 1 = 0 := by
    unfold transverseInvariantDet
    linear_combination A (transverseDirection 0)*hC' - C (transverseDirection 0)*hA'
  have h0' := (mul_eq_zero.mp h0).resolve_left hDet
  have h1' := (mul_eq_zero.mp h1).resolve_left hDet
  simpa only [h0',h1',zero_smul,zero_add] using transversePair_expansion v

/-- At a regular Boozer point, two independent angularly constant
axisymmetric invariants identify the Boozer angular tangent. Its scale
is fixed by the toroidal component of the original covariant one-form. -/
theorem angularTangent_eq_covariantRotation
    {D : (Transverse × ℝ) →L[ℝ] Vec3 ℝ} (hInv : D.IsInvertible)
    {A C : Vec3 ℝ →L[ℝ] ℝ} {B W : Vec3 ℝ} {G : ℝ}
    (hDet : transverseInvariantDet (A.comp D) (C.comp D) ≠ 0)
    (hA : A (D angularDirection) = 0) (hC : C (D angularDirection) = 0)
    (hAW : A W = 0) (hCW : C W = 0)
    (hCov : B ⬝ᵥ D angularDirection = G) (hNonzero : B ⬝ᵥ W ≠ 0) :
    D angularDirection = (G / (B ⬝ᵥ W)) • W := by
  obtain ⟨e,he⟩ := hInv
  let v := e.symm W
  have hv : D v = W := by rw [← he]; exact e.apply_symm_apply W
  have hV := invariant_kernel_toroidal hDet hA hC
    (show (A.comp D) v = 0 by simpa only [ContinuousLinearMap.comp_apply,hv] using hAW)
    (show (C.comp D) v = 0 by simpa only [ContinuousLinearMap.comp_apply,hv] using hCW)
  have hScale : W = v.2 • D angularDirection := by
    exact hv.symm.trans (by simpa only [map_smul] using congrArg D hV)
  have hDot : B ⬝ᵥ W = v.2 * G := by
    rw [hScale,dotProduct_smul,hCov]
    rfl
  have heq : G / (B ⬝ᵥ W) * v.2 = 1 := by
    rw [← mul_div_right_comm,mul_comm G v.2,← hDot,div_self hNonzero]
  calc
    _ = (G / (B ⬝ᵥ W) * v.2) • D angularDirection := by rw [heq,one_smul]
    _ = (G / (B ⬝ᵥ W)) • W := by rw [← smul_smul,← hScale]

/-- The exact toroidal rotation ODE, with arbitrary fixed radius and
height and a constant angular speed. -/
theorem referenceLine_of_constant_rotation
    {q : ℝ → Vec3 ℝ} {rate : ℝ}
    (hODE : ∀ t, HasDerivAt q (rate • toroidalRotationVector (q t)) t) :
    ∀ t, q t = toroidalRotation (rate*t) (q 0) := by
  by_cases hRate : rate = 0
  · have hd (t : ℝ) : HasDerivAt q 0 t := by simpa [hRate] using hODE t
    have hConst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    intro t
    rw [hConst t 0]
    ext i
    fin_cases i <;> simp [toroidalRotation,hRate]
  · let r := fun s : ℝ => q (rate⁻¹*s)
    have hR (s : ℝ) : HasDerivAt r ![-r s 1,r s 0,0] s := by
      have hd := (hODE (rate⁻¹*s)).scomp s ((hasDerivAt_id s).const_mul rate⁻¹)
      rw [smul_smul,mul_one,inv_mul_cancel₀ hRate,one_smul] at hd
      exact hd
    have hInit : r 0 = q 0 := by simp [r]
    intro t
    have hEval : r (rate*t) = q t := by
      change q (rate⁻¹*(rate*t)) = q t
      rw [← mul_assoc,inv_mul_cancel₀ hRate,one_mul]
    rw [← hEval,Vacuum.pureToroidalReferenceLine_rotation hR,hInit,toroidalRotation]

/-- Periodic Cartesian rotation at positive radius has integral angular
speed when its parameter period is (2pi). -/
theorem referenceLine_rotationRate_integer {q : ℝ → Vec3 ℝ} {rate : ℝ}
    (hRadius : q 0 0^2+q 0 1^2 ≠ 0) (hPeriod : Function.Periodic q (2*Real.pi))
    (hODE : ∀ t, HasDerivAt q (rate • toroidalRotationVector (q t)) t) :
    ∃ k : ℤ, rate = k := by
  have hR : q (2*Real.pi) = q 0 := by simpa only [zero_add] using hPeriod 0
  rw [referenceLine_of_constant_rotation hODE] at hR
  have hX := congrArg (fun x : Vec3 ℝ => x 0) hR
  have hY := congrArg (fun x : Vec3 ℝ => x 1) hR
  change Real.cos (rate*(2*Real.pi))*q 0 0-Real.sin (rate*(2*Real.pi))*q 0 1 = q 0 0 at hX
  change Real.sin (rate*(2*Real.pi))*q 0 0+Real.cos (rate*(2*Real.pi))*q 0 1 = q 0 1 at hY
  have hE : (q 0 0^2+q 0 1^2)*(Real.cos (rate*(2*Real.pi))-1) = 0 := by
    linear_combination q 0 0 * hX + q 0 1 * hY
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp (sub_eq_zero.mp ((mul_eq_zero.mp hE).resolve_left hRadius))
  exact ⟨k,(mul_right_cancel₀ (by positivity : 2*Real.pi ≠ 0) hk).symm⟩

/-- The two physical scalar invariants determining a Boozer reference
chart can be differentiated in the original disk coordinates. -/
private theorem transverseInvariant_pullback_deriv
    {chart : Transverse × ℝ → Vec3 ℝ} {f : Vec3 ℝ → ℝ} {F : Transverse → ℝ}
    {s : Set Transverse} (hs : IsOpen s) {w : Transverse} (hw : w ∈ s) (t : ℝ)
    (hChart : DifferentiableAt ℝ chart (w,t)) (hf : DifferentiableAt ℝ f (chart (w,t)))
    (hF : DifferentiableAt ℝ F w) (hPullback : ∀ w ∈ s, ∀ t : ℝ, f (chart (w,t)) = F w) :
    (fderiv ℝ f (chart (w,t))).comp (fderiv ℝ chart (w,t)) =
      (fderiv ℝ F w).comp (ContinuousLinearMap.fst ℝ Transverse ℝ) := by
  have hEq : f ∘ chart =ᶠ[𝓝 (w,t)] F ∘ Prod.fst := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually (hs.mem_nhds hw)] with p hp
    exact hPullback p.1 hp p.2
  have hD := hf.hasFDerivAt.comp (w,t) hChart.hasFDerivAt
  have hDf := hF.hasFDerivAt.comp (w,t) (ContinuousLinearMap.fst ℝ Transverse ℝ).hasFDerivAt
  exact hD.unique (hDf.congr_of_eventuallyEq hEq)

/-- The toroidal magnetic component measured against the physical
rotation vector, (R B_phi). -/
def toroidalMagneticMomentum (B : Vec3 ℝ → Vec3 ℝ) (q : Vec3 ℝ) : ℝ :=
  B q ⬝ᵥ toroidalRotationVector q

set_option maxHeartbeats 450000 in
/-- The exact periodic reference chart is equivariant if two independent
physical rotation invariants have angularly constant pullbacks. The
original covariant toroidal row fixes the speed, and unit speed on the
axis selects the same integral rotation on nearby surfaces. -/
theorem axisymmetricBoozerReference_equivariance
    {chart : Transverse × ℝ → Vec3 ℝ} {B : Vec3 ℝ → Vec3 ℝ}
    {f g : Vec3 ℝ → ℝ} {F G toroidalCov : Transverse → ℝ}
    {s : Set Transverse} (hs : IsOpen s) (h0s : 0 ∈ s)
    (hChart : ∀ w ∈ s, ∀ t : ℝ, DifferentiableAt ℝ chart (w,t) ∧
      (fderiv ℝ chart (w,t)).IsInvertible)
    (hRadius : ∀ w ∈ s, chart (w,0) 0^2+chart (w,0) 1^2 ≠ 0)
    (hPeriod : ∀ w ∈ s, Function.Periodic (fun t => chart (w,t)) (2*Real.pi))
    (hPullbackF : ∀ w ∈ s, ∀ t : ℝ, f (chart (w,t)) = F w)
    (hPullbackG : ∀ w ∈ s, ∀ t : ℝ, g (chart (w,t)) = G w)
    (hF : ContDiffAt ℝ 1 F 0) (hG : ContDiffAt ℝ 1 G 0)
    (hRank :
      fderiv ℝ F 0 (transverseBasis 0)*fderiv ℝ G 0 (transverseBasis 1) -
        fderiv ℝ F 0 (transverseBasis 1)*fderiv ℝ G 0 (transverseBasis 0) ≠ 0)
    (hPhysical : ∀ w ∈ s, ∀ t : ℝ, let q := chart (w,t)
      DifferentiableAt ℝ f q ∧ DifferentiableAt ℝ g q ∧
      fderiv ℝ f q (toroidalRotationVector q) = 0 ∧ fderiv ℝ g q (toroidalRotationVector q) = 0)
    (hMomentum : ∀ w ∈ s, ∀ t : ℝ, let q := chart (w,t)
      DifferentiableAt ℝ (toroidalMagneticMomentum B) q ∧
      fderiv ℝ (toroidalMagneticMomentum B) q (toroidalRotationVector q) = 0 ∧
      toroidalMagneticMomentum B q ≠ 0)
    (hCov : ∀ w ∈ s, ∀ t : ℝ,
      B (chart (w,t)) ⬝ᵥ fderiv ℝ chart (w,t) (0,1) = toroidalCov w)
    (hCovC : ContinuousAt toroidalCov 0)
    (hAxisSpeed : toroidalCov 0 / toroidalMagneticMomentum B (chart (0,0)) = 1) :
    ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, chart (w,t) = toroidalRotation t (chart (w,0)) := by
  let det : Transverse → ℝ := fun w =>
    fderiv ℝ F w (transverseBasis 0)*fderiv ℝ G w (transverseBasis 1) -
      fderiv ℝ F w (transverseBasis 1)*fderiv ℝ G w (transverseBasis 0)
  have hFd : ContinuousAt (fderiv ℝ F) 0 := (hF.fderiv_right (by norm_num : (0 : WithTop ℕ∞)+1 ≤ 1)).continuousAt
  have hGd : ContinuousAt (fderiv ℝ G) 0 := (hG.fderiv_right (by norm_num : (0 : WithTop ℕ∞)+1 ≤ 1)).continuousAt
  have hDet : ContinuousAt det 0 := by
    exact ((hFd.clm_apply continuousAt_const).mul (hGd.clm_apply continuousAt_const)).sub
      ((hFd.clm_apply continuousAt_const).mul (hGd.clm_apply continuousAt_const))
  have hRegularF : ∀ᶠ w : Transverse in 𝓝 0, DifferentiableAt ℝ F w :=
    (hF.eventually (by norm_num)).mono (fun _ h => h.differentiableAt (by norm_num))
  have hRegularG : ∀ᶠ w : Transverse in 𝓝 0, DifferentiableAt ℝ G w :=
    (hG.eventually (by norm_num)).mono (fun _ h => h.differentiableAt (by norm_num))
  let ell := toroidalMagneticMomentum B
  let rate : Transverse → ℝ := fun w => toroidalCov w / ell (chart (w,0))
  have hChartC : ContinuousAt (fun w : Transverse => chart (w,0)) 0 :=
    ContinuousAt.comp (g := chart) (f := fun w : Transverse => (w,0))
      (hChart 0 h0s 0).1.continuousAt (continuous_id.prodMk continuous_const).continuousAt
  have hRateC : ContinuousAt rate 0 :=
    hCovC.div (ContinuousAt.comp (g := ell) (f := fun w : Transverse => chart (w,0))
      (hMomentum 0 h0s 0).1.continuousAt hChartC) (hMomentum 0 h0s 0).2.2
  have hRateNear : ∀ᶠ w : Transverse in 𝓝 0, rate w ∈ Ioo (0 : ℝ) 2 :=
    hRateC.eventually (isOpen_Ioo.mem_nhds (by simp [rate,ell,hAxisSpeed]))
  have hDetNear : ∀ᶠ w : Transverse in 𝓝 0, det w ≠ 0 := hDet.eventually (isOpen_ne.mem_nhds hRank)
  have hNear : ∀ᶠ w in 𝓝 (0 : Transverse), w ∈ s := hs.mem_nhds h0s
  filter_upwards [hNear,hRegularF,hRegularG,hDetNear,hRateNear] with w hw hf hg hd hSpeed
  have hDir (t : ℝ) : fderiv ℝ chart (w,t) angularDirection =
      (toroidalCov w / ell (chart (w,t))) • toroidalRotationVector (chart (w,t)) := by
    obtain ⟨hc,hi⟩ := hChart w hw t
    obtain ⟨hdf,hdg,hrf,hrg⟩ := hPhysical w hw t
    have hLeft := transverseInvariant_pullback_deriv hs hw t hc hdf hf hPullbackF
    have hRight := transverseInvariant_pullback_deriv hs hw t hc hdg hg hPullbackG
    refine angularTangent_eq_covariantRotation hi ?_ ?_ ?_ hrf hrg (hCov w hw t) (hMomentum w hw t).2.2
    · change transverseInvariantDet
        ((fderiv ℝ f (chart (w,t))).comp (fderiv ℝ chart (w,t)))
        ((fderiv ℝ g (chart (w,t))).comp (fderiv ℝ chart (w,t))) ≠ 0
      rw [hLeft,hRight]
      exact hd
    · change ((fderiv ℝ f (chart (w,t))).comp (fderiv ℝ chart (w,t))) angularDirection = 0
      rw [hLeft]
      simp [angularDirection]
    · change ((fderiv ℝ g (chart (w,t))).comp (fderiv ℝ chart (w,t))) angularDirection = 0
      rw [hRight]
      simp [angularDirection]
  have hPath (t : ℝ) : HasDerivAt (fun t => chart (w,t))
      ((toroidalCov w / ell (chart (w,t))) • toroidalRotationVector (chart (w,t))) t := by
    have hP : HasDerivAt (fun θ => (w,θ)) angularDirection t :=
      (hasDerivAt_const t w).prodMk (hasDerivAt_id t)
    have hC := (hChart w hw t).1.hasFDerivAt.comp_hasDerivAt t hP
    rw [hDir] at hC
    exact hC
  have hEll (t : ℝ) : HasDerivAt (fun t => ell (chart (w,t))) 0 t := by
    have hU : HasDerivAt (fun t => ell (chart (w,t)))
        (fderiv ℝ ell (chart (w,t))
          ((toroidalCov w / ell (chart (w,t))) • toroidalRotationVector (chart (w,t)))) t :=
      (hMomentum w hw t).1.hasFDerivAt.comp_hasDerivAt t (l := ell)
        (f := fun t : ℝ => chart (w,t)) (hPath t)
    rw [map_smul,(hMomentum w hw t).2.1,smul_zero] at hU
    exact hU
  have hConst (t : ℝ) : ell (chart (w,t)) = ell (chart (w,0)) :=
    is_const_of_deriv_eq_zero (fun θ => (hEll θ).differentiableAt) (fun θ => (hEll θ).deriv) t 0
  have hODE (t : ℝ) : HasDerivAt (fun t => chart (w,t)) (rate w • toroidalRotationVector (chart (w,t))) t := by
    simpa only [rate,hConst t] using hPath t
  obtain ⟨k,hk⟩ := referenceLine_rotationRate_integer (hRadius w hw) (hPeriod w hw) hODE
  have hK0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) from hk ▸ hSpeed.1)
  have hK2 : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < (2 : ℝ) from hk ▸ hSpeed.2)
  have h1 : rate w = 1 := by simpa [show k = 1 by omega] using hk
  intro t
  simpa only [h1,one_mul] using referenceLine_of_constant_rotation hODE t

/-- The second invariant is the physical directional derivative of
strength along the magnetic field. -/
noncomputable def magneticStrengthSlope (B : Vec3 ℝ → Vec3 ℝ) (b : Vec3 ℝ → ℝ) (q : Vec3 ℝ) : ℝ :=
  fderiv ℝ b q (B q)

/-- The exact Boozer contravariant direction computes the second
invariant in the original disk labels, where QA eliminates the
toroidal derivative of the first invariant. -/
theorem magneticStrengthSlope_pullback
    {chart : Transverse × ℝ → Vec3 ℝ} {B : Vec3 ℝ → Vec3 ℝ}
    {b : Vec3 ℝ → ℝ} {F pitch scale : Transverse → ℝ}
    {s : Set Transverse} (hs : IsOpen s) {w : Transverse} (hw : w ∈ s) (t : ℝ)
    (hChart : DifferentiableAt ℝ chart (w,t)) (hb : DifferentiableAt ℝ b (chart (w,t)))
    (hF : DifferentiableAt ℝ F w) (hPullback : ∀ w ∈ s, ∀ t : ℝ, b (chart (w,t)) = F w)
    (hScale : scale w ≠ 0)
    (hContra : fderiv ℝ chart (w,t) (pitch w • poloidalGenerator w,1) =
      scale w • B (chart (w,t))) :
    magneticStrengthSlope B b (chart (w,t)) =
      (pitch w / scale w) * fderiv ℝ F w (poloidalGenerator w) := by
  have hD := transverseInvariant_pullback_deriv hs hw t hChart hb hF hPullback
  have hV := congrArg (fun L : (Transverse × ℝ) →L[ℝ] ℝ => L (pitch w • poloidalGenerator w,1)) hD
  change fderiv ℝ b (chart (w,t)) (fderiv ℝ chart (w,t) (pitch w • poloidalGenerator w,1)) =
    fderiv ℝ F w (pitch w • poloidalGenerator w) at hV
  simp only [hContra,map_smul,smul_eq_mul] at hV
  unfold magneticStrengthSlope
  field_simp
  linear_combination hV

private def poloidalGeneratorCLM : Transverse →L[ℝ] Transverse :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (transverseBasis 1) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (transverseBasis 0)

private theorem poloidalGeneratorCLM_apply (w : Transverse) :
    poloidalGeneratorCLM w = poloidalGenerator w := rfl

private theorem poloidalGeneratorCLM_basis_zero :
    poloidalGeneratorCLM (transverseBasis 0) = transverseBasis 1 := by
  rw [poloidalGeneratorCLM_apply]
  ext i
  fin_cases i <;> simp [poloidalGenerator,transverseBasis]

private theorem poloidalGeneratorCLM_basis_one :
    poloidalGeneratorCLM (transverseBasis 1) = -transverseBasis 0 := by
  rw [poloidalGeneratorCLM_apply]
  ext i
  fin_cases i <;> simp [poloidalGenerator,transverseBasis]

/-- The derivative at the axis of the true pulled-back second invariant
is the ninety-degree rotation of the first strength gradient, scaled
by the nonzero reference transport factor. -/
theorem fderiv_magneticStrengthSlope_pullback
    {F pitch scale : Transverse → ℝ}
    (hF : ContDiffAt ℝ 2 F 0) (hP : ContDiffAt ℝ 1 pitch 0)
    (hT : ContDiffAt ℝ 1 scale 0) (hT0 : scale 0 ≠ 0) :
    let g := fun w => (pitch w / scale w) * fderiv ℝ F w (poloidalGenerator w)
    ContDiffAt ℝ 1 g 0 ∧
    fderiv ℝ g 0 (transverseBasis 0) = (pitch 0/scale 0) * fderiv ℝ F 0 (transverseBasis 1) ∧
    fderiv ℝ g 0 (transverseBasis 1) = -(pitch 0/scale 0) * fderiv ℝ F 0 (transverseBasis 0) := by
  intro g
  let J := poloidalGeneratorCLM
  have hFD := hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)
  have hJ : ContDiffAt ℝ 1 J 0 := J.contDiff.contDiffAt
  have hQ := hP.div hT hT0
  have hD : HasFDerivAt (fun w => fderiv ℝ F w (J w)) ((fderiv ℝ F 0).comp J) 0 := by
    have h := ((hFD.differentiableAt (by norm_num)).hasFDerivAt.clm_apply J.hasFDerivAt)
    convert h using 1
    apply ContinuousLinearMap.ext
    intro w
    simp [J]
  have h := (hQ.differentiableAt (by norm_num)).hasFDerivAt.mul hD
  have hEq : fderiv ℝ g 0 = (pitch 0/scale 0) • ((fderiv ℝ F 0).comp J) := by
    change fderiv ℝ (pitch / scale * fun w => fderiv ℝ F w (J w)) 0 = _
    rw [h.fderiv]
    simp
  refine ⟨hQ.mul (hFD.clm_apply hJ),?_,?_⟩
  · rw [hEq,smul_apply,ContinuousLinearMap.comp_apply]
    rw [show J (transverseBasis 0) = transverseBasis 1 from poloidalGeneratorCLM_basis_zero]
    rfl
  · rw [hEq,smul_apply,ContinuousLinearMap.comp_apply]
    rw [show J (transverseBasis 1) = -transverseBasis 0 from poloidalGeneratorCLM_basis_one,map_neg]
    simp [smul_eq_mul]

/-- Rotation is a bounded linear map in the spatial variable. -/
def toroidalRotationCLM (t : ℝ) : Vec3 ℝ →L[ℝ] Vec3 ℝ :=
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
  ContinuousLinearMap.pi ![Real.cos t • P 0-Real.sin t • P 1,Real.sin t • P 0+Real.cos t • P 1,P 2]

theorem toroidalRotationCLM_apply (t : ℝ) (q : Vec3 ℝ) :
    toroidalRotationCLM t q = toroidalRotation t q := by
  ext i
  fin_cases i <;> simp [toroidalRotationCLM,toroidalRotation,smul_apply]

theorem toroidalRotation_zero (q : Vec3 ℝ) : toroidalRotation 0 q = q := by
  ext i
  fin_cases i <;> simp [toroidalRotation]

theorem toroidalRotation_dot (t : ℝ) (u v : Vec3 ℝ) :
    toroidalRotation t u ⬝ᵥ toroidalRotation t v = u ⬝ᵥ v := by
  simp [toroidalRotation,dotProduct,Fin.sum_univ_three]
  linear_combination (u 0*v 0+u 1*v 1)*Real.sin_sq_add_cos_sq t

theorem toroidalRotation_rotatesGenerator (t : ℝ) (q : Vec3 ℝ) :
    toroidalRotation t (toroidalRotationVector q) = toroidalRotationVector (toroidalRotation t q) := by
  ext i
  fin_cases i <;> simp [toroidalRotation,toroidalRotationVector] <;> ring

theorem hasDerivAt_toroidalRotation (t : ℝ) (q : Vec3 ℝ) :
    HasDerivAt (fun θ => toroidalRotation θ q) (toroidalRotationVector (toroidalRotation t q)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun x => Real.cos x*q 0-Real.sin x*q 1)
      (-(Real.sin t*q 0+Real.cos t*q 1)) t
    exact (((Real.hasDerivAt_cos t).mul_const (q 0)).sub
      ((Real.hasDerivAt_sin t).mul_const (q 1))).congr_deriv (by ring)
  · change HasDerivAt (fun x => Real.sin x*q 0+Real.cos x*q 1)
      (Real.cos t*q 0-Real.sin t*q 1) t
    exact (((Real.hasDerivAt_sin t).mul_const (q 0)).add
      ((Real.hasDerivAt_cos t).mul_const (q 1))).congr_deriv (by ring)
  · exact hasDerivAt_const t (q 2)

/-- Axisymmetry of the physical vector field on the reference tube. Both
rotated positions used in the identity belong to the physical domain. -/
def ToroidallyEquivariantOn (B : Vec3 ℝ → Vec3 ℝ) (s : Set (Vec3 ℝ)) : Prop :=
  ∀ t : ℝ, ∀ q ∈ s, toroidalRotation t q ∈ s →
    B (toroidalRotation t q) = toroidalRotation t (B q)

private theorem toroidalInvariant_deriv_zero
    {f : Vec3 ℝ → ℝ} {s : Set (Vec3 ℝ)} (hs : IsOpen s) {q : Vec3 ℝ} (hq : q ∈ s)
    (hf : DifferentiableAt ℝ f q)
    (hInv : ∀ t : ℝ, toroidalRotation t q ∈ s → f (toroidalRotation t q) = f q) :
    fderiv ℝ f q (toroidalRotationVector q) = 0 := by
  have hCurve : HasDerivAt (fun θ => toroidalRotation θ q) (toroidalRotationVector q) 0 := by
    simpa only [toroidalRotation_zero] using hasDerivAt_toroidalRotation 0 q
  have hComp := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hCurve (toroidalRotation_zero q).symm
  have hM : toroidalRotation 0 q ∈ s := by simpa only [toroidalRotation_zero] using hq
  have hEq : (fun θ => f (toroidalRotation θ q)) =ᶠ[𝓝 0] fun _ => f q :=
    (hCurve.continuousAt.eventually (hs.mem_nhds hM)).mono hInv
  exact (hComp.congr_of_eventuallyEq hEq.symm).unique (hasDerivAt_const _ _)

private theorem toroidalInvariant_deriv_rotate
    {f : Vec3 ℝ → ℝ} {s : Set (Vec3 ℝ)} (hs : IsOpen s) {q : Vec3 ℝ} (hq : q ∈ s)
    {t : ℝ} (ht : toroidalRotation t q ∈ s)
    (hf : ∀ q ∈ s, DifferentiableAt ℝ f q)
    (hInv : ∀ t : ℝ, ∀ q ∈ s, toroidalRotation t q ∈ s → f (toroidalRotation t q) = f q) :
    (fderiv ℝ f (toroidalRotation t q)).comp (toroidalRotationCLM t) = fderiv ℝ f q := by
  let R := toroidalRotationCLM t
  have ht' : R q ∈ s := by simpa only [R,toroidalRotationCLM_apply] using ht
  have hNear : ∀ᶠ p : Vec3 ℝ in 𝓝 q, R p ∈ s := R.continuous.continuousAt.eventually (hs.mem_nhds ht')
  have hEq : f ∘ R =ᶠ[𝓝 q] f := by
    filter_upwards [hs.mem_nhds hq,hNear] with p hp hr
    simpa only [R,Function.comp_apply,toroidalRotationCLM_apply] using
      hInv t p hp (by simpa only [R,toroidalRotationCLM_apply] using hr)
  have h := (hf (R q) ht').hasFDerivAt.comp q R.hasFDerivAt
  simpa only [R,toroidalRotationCLM_apply] using
    (h.congr_of_eventuallyEq hEq.symm).unique (hf q hq).hasFDerivAt

/-- Euclidean field strength for the original reference vector field. -/
noncomputable def physicalMagneticStrength (B : Vec3 ℝ → Vec3 ℝ) (q : Vec3 ℝ) : ℝ :=
  Real.sqrt (B q ⬝ᵥ B q)

theorem physicalMagneticStrength_contDiffAt {B : Vec3 ℝ → Vec3 ℝ} {q : Vec3 ℝ}
    {n : WithTop ℕ∞} (hB : ContDiffAt ℝ n B q) (hNonzero : B q ≠ 0) :
    ContDiffAt ℝ n (physicalMagneticStrength B) q := by
  have hi (i : Fin 3) := contDiffAt_pi.mp hB i
  have hSq : ContDiffAt ℝ n (fun q => B q ⬝ᵥ B q) q := by
    simp [dotProduct,Fin.sum_univ_three]
    fun_prop
  exact hSq.sqrt (mt dotProduct_self_eq_zero.mp hNonzero)

theorem ToroidallyEquivariantOn.strength_invariant
    {B : Vec3 ℝ → Vec3 ℝ} {s : Set (Vec3 ℝ)} (h : ToroidallyEquivariantOn B s)
    (t : ℝ) {q : Vec3 ℝ} (hq : q ∈ s) (ht : toroidalRotation t q ∈ s) :
    physicalMagneticStrength B (toroidalRotation t q) = physicalMagneticStrength B q := by
  rw [physicalMagneticStrength,physicalMagneticStrength,h t q hq ht,toroidalRotation_dot]

theorem ToroidallyEquivariantOn.strengthSlope_invariant
    {B : Vec3 ℝ → Vec3 ℝ} {s : Set (Vec3 ℝ)} (h : ToroidallyEquivariantOn B s)
    (hs : IsOpen s) (hF : ∀ q ∈ s, DifferentiableAt ℝ (physicalMagneticStrength B) q)
    (t : ℝ) {q : Vec3 ℝ} (hq : q ∈ s) (ht : toroidalRotation t q ∈ s) :
    magneticStrengthSlope B (physicalMagneticStrength B) (toroidalRotation t q) =
      magneticStrengthSlope B (physicalMagneticStrength B) q := by
  have hd := toroidalInvariant_deriv_rotate hs hq ht hF (fun t _ hq ht => h.strength_invariant t hq ht)
  have he := congrArg (fun L : Vec3 ℝ →L[ℝ] ℝ => L (B q)) hd
  simpa only [magneticStrengthSlope, h t q hq ht,ContinuousLinearMap.comp_apply,
    toroidalRotationCLM_apply] using he

theorem ToroidallyEquivariantOn.momentum_invariant
    {B : Vec3 ℝ → Vec3 ℝ} {s : Set (Vec3 ℝ)} (h : ToroidallyEquivariantOn B s)
    (t : ℝ) {q : Vec3 ℝ} (hq : q ∈ s) (ht : toroidalRotation t q ∈ s) :
    toroidalMagneticMomentum B (toroidalRotation t q) = toroidalMagneticMomentum B q := by
  rw [toroidalMagneticMomentum,toroidalMagneticMomentum,h t q hq ht,← toroidalRotation_rotatesGenerator,
    toroidalRotation_dot]

set_option maxHeartbeats 450000 in
/-- The original axisymmetric QA reference chart is equivariant on a
common disk neighborhood under the actual Boozer covariant and
contravariant equations. A nonzero reference pitch and strength slope
make the two required scalar invariants independent at the axis. -/
theorem axisymmetricQABoozerReference_equivariance
    {chart : Transverse × ℝ → Vec3 ℝ} {B : Vec3 ℝ → Vec3 ℝ}
    {F pitch scale toroidalCov : Transverse → ℝ} {s : Set Transverse} {physical : Set (Vec3 ℝ)}
    (hs : IsOpen s) (h0s : 0 ∈ s) (hPhys : IsOpen physical)
    (hMap : ∀ w ∈ s, ∀ t : ℝ, chart (w,t) ∈ physical)
    (hChart : ∀ w ∈ s, ∀ t : ℝ, DifferentiableAt ℝ chart (w,t) ∧
      (fderiv ℝ chart (w,t)).IsInvertible)
    (hRadius : ∀ w ∈ s, chart (w,0) 0^2+chart (w,0) 1^2 ≠ 0)
    (hPeriod : ∀ w ∈ s, Function.Periodic (fun t => chart (w,t)) (2*Real.pi))
    (hB : ContDiffOn ℝ 2 B physical) (hBPositive : ∀ q ∈ physical, B q ≠ 0)
    (hSymm : ToroidallyEquivariantOn B physical)
    (hQA : ∀ w ∈ s, ∀ t : ℝ, physicalMagneticStrength B (chart (w,t)) = F w)
    (hF : ContDiffOn ℝ 2 F s) (hFu : fderiv ℝ F 0 (transverseBasis 0) ≠ 0)
    (hPitch : ContDiffAt ℝ 1 pitch 0) (hPitch0 : pitch 0 ≠ 0)
    (hScale : ContDiffAt ℝ 1 scale 0) (hScaleNZ : ∀ w ∈ s, scale w ≠ 0)
    (hMomentumNZ : ∀ w ∈ s, ∀ t : ℝ, toroidalMagneticMomentum B (chart (w,t)) ≠ 0)
    (hCov : ∀ w ∈ s, ∀ t : ℝ, B (chart (w,t)) ⬝ᵥ fderiv ℝ chart (w,t) (0,1) = toroidalCov w)
    (hCovC : ContinuousAt toroidalCov 0)
    (hAxisSpeed : toroidalCov 0 / toroidalMagneticMomentum B (chart (0,0)) = 1)
    (hContra : ∀ w ∈ s, ∀ t : ℝ,
      fderiv ℝ chart (w,t) (pitch w • poloidalGenerator w,1) = scale w • B (chart (w,t))) :
    ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, chart (w,t) = toroidalRotation t (chart (w,0)) := by
  let b := physicalMagneticStrength B
  let H := magneticStrengthSlope B b
  let G := fun w => (pitch w / scale w) * fderiv ℝ F w (poloidalGenerator w)
  have hBC (q : Vec3 ℝ) (hq : q ∈ physical) : ContDiffAt ℝ 2 B q :=
    hB.contDiffAt (hPhys.mem_nhds hq)
  have hbC (q : Vec3 ℝ) (hq : q ∈ physical) : ContDiffAt ℝ 2 b q :=
    physicalMagneticStrength_contDiffAt (hBC q hq) (hBPositive q hq)
  have hbD (q : Vec3 ℝ) (hq : q ∈ physical) : DifferentiableAt ℝ b q :=
    (hbC q hq).differentiableAt (by norm_num)
  have hHD (q : Vec3 ℝ) (hq : q ∈ physical) : DifferentiableAt ℝ H q :=
    (((hbC q hq).fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply
      ((hBC q hq).of_le (by norm_num))).differentiableAt (by norm_num)
  have hMD (q : Vec3 ℝ) (hq : q ∈ physical) : DifferentiableAt ℝ (toroidalMagneticMomentum B) q := by
    have hi (i : Fin 3) := contDiffAt_pi.mp (hBC q hq) i
    have hM : ContDiffAt ℝ 2 (toroidalMagneticMomentum B) q := by
      change ContDiffAt ℝ 2 (fun p => B p ⬝ᵥ toroidalRotationVector p) q
      simp [toroidalRotationVector,dotProduct,Fin.sum_univ_three]
      fun_prop
    exact hM.differentiableAt (by norm_num)
  have hG (w : Transverse) (hw : w ∈ s) (t : ℝ) : H (chart (w,t)) = G w :=
    magneticStrengthSlope_pullback hs hw t (hChart w hw t).1 (hbD _ (hMap w hw t))
      ((hF.contDiffAt (hs.mem_nhds hw)).differentiableAt (by norm_num)) hQA
      (hScaleNZ w hw) (hContra w hw t)
  have hFC := hF.contDiffAt (hs.mem_nhds h0s)
  obtain ⟨hGC,hGu,hGv⟩ := fderiv_magneticStrengthSlope_pullback hFC hPitch hScale (hScaleNZ 0 h0s)
  have hRank :
      fderiv ℝ F 0 (transverseBasis 0) * fderiv ℝ G 0 (transverseBasis 1) -
        fderiv ℝ F 0 (transverseBasis 1) * fderiv ℝ G 0 (transverseBasis 0) ≠ 0 := by
    change fderiv ℝ G 0 (transverseBasis 0) = _ at hGu
    change fderiv ℝ G 0 (transverseBasis 1) = _ at hGv
    rw [hGu,hGv]
    let u := fderiv ℝ F 0 (transverseBasis 0)
    let v := fderiv ℝ F 0 (transverseBasis 1)
    have huv : 0 < u^2+v^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hFu) (sq_nonneg _)
    change u * (-(pitch 0 / scale 0) * u) - v * (pitch 0 / scale 0 * v) ≠ 0
    rw [show u*(-(pitch 0/scale 0)*u)-v*(pitch 0/scale 0*v) =
      -(pitch 0/scale 0)*(u^2+v^2) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hPitch0 (hScaleNZ 0 h0s))) huv.ne'
  apply axisymmetricBoozerReference_equivariance hs h0s hChart hRadius hPeriod hQA hG
    (hFC.of_le (by norm_num)) hGC hRank ?_ ?_ hCov hCovC hAxisSpeed
  · intro w hw t
    let q := chart (w,t)
    have hq : q ∈ physical := hMap w hw t
    refine ⟨hbD q hq,hHD q hq,?_,?_⟩
    · exact toroidalInvariant_deriv_zero hPhys hq (hbD q hq) (fun θ => hSymm.strength_invariant θ hq)
    · exact toroidalInvariant_deriv_zero hPhys hq (hHD q hq)
        (fun θ => hSymm.strengthSlope_invariant hPhys hbD θ hq)
  · intro w hw t
    let q := chart (w,t)
    have hq : q ∈ physical := hMap w hw t
    exact ⟨hMD q hq,toroidalInvariant_deriv_zero hPhys hq (hMD q hq)
      (fun θ => hSymm.momentum_invariant θ hq),hMomentumNZ w hw t⟩

/-- A reference chart and frame that both rotate with the physical
toroidal angle have constant actual Frenet offsets near the axis. -/
theorem referenceFrenetOffsets_eventually_constant
    {chart : Vec3 ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ}
    (hChart : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      chart (transverseSlice t w) = toroidalRotation t (chart (transverseSlice 0 w)))
    (hFrame : ∀ t i, frame t i = toroidalRotation t (frame 0 i)) :
    let axis := fun t => chart (transverseSlice t 0)
    ∀ᶠ w : Transverse in 𝓝 0, ∀ (t : ℝ) (i : Fin 3),
      meridionalOffsets (physicalFrameOffsets chart axis frame) t i w =
        meridionalOffsets (physicalFrameOffsets chart axis frame) 0 i w := by
  intro axis
  have h0 := hChart.self_of_nhds
  have hAngle (t : ℝ) (w : Transverse) : transverseSlice t w 2 = t := by
    rw [transverseSlice_coordinates]
    rfl
  filter_upwards [hChart] with w hw t i
  change frame (transverseSlice t w 2) i ⬝ᵥ
      (chart (transverseSlice t w)-axis (transverseSlice t w 2)) =
    frame (transverseSlice 0 w 2) i ⬝ᵥ (chart (transverseSlice 0 w)-axis (transverseSlice 0 w 2))
  rw [hAngle,hAngle,hFrame t i,hw t]
  change toroidalRotation t (frame 0 i) ⬝ᵥ
      (toroidalRotation t (chart (transverseSlice 0 w)) - chart (transverseSlice t 0)) =
    frame 0 i ⬝ᵥ (chart (transverseSlice 0 w)-chart (transverseSlice 0 0))
  rw [h0 t, ← toroidalRotationCLM_apply t (chart (transverseSlice 0 w)),
    ← toroidalRotationCLM_apply t (chart (transverseSlice 0 0)), ← map_sub,toroidalRotationCLM_apply,
    toroidalRotation_dot]

/-- All ordinary transverse Taylor jets of the actual reference frame
offsets are independent of the toroidal angle. -/
theorem referenceFrenetOffsetTaylor_constant
    {chart : Vec3 ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ}
    (hChart : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      chart (transverseSlice t w) = toroidalRotation t (chart (transverseSlice 0 w)))
    (hFrame : ∀ t i, frame t i = toroidalRotation t (frame 0 i))
    (n : ℕ) (t : ℝ) (i : Fin 3) :
    let offsets := physicalFrameOffsets chart (fun θ => chart (transverseSlice θ 0)) frame
    diskTaylor (meridionalOffsets offsets t i) n = diskTaylor (meridionalOffsets offsets 0 i) n := by
  intro offsets
  have hEq : meridionalOffsets offsets t i =ᶠ[𝓝 0] meridionalOffsets offsets 0 i :=
    (referenceFrenetOffsets_eventually_constant hChart hFrame).mono (fun _ h => h t i)
  unfold diskTaylor
  apply Finset.sum_congr rfl
  intro k _
  rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds]

/-- The actual toroidal derivatives of the same reference Frenet offsets
vanish. Only the first derivative along the toroidal slice is used. -/
theorem referenceFrenetOffsets_toroidal_zero
    {chart : Vec3 ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ}
    (hChart : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      chart (transverseSlice t w) = toroidalRotation t (chart (transverseSlice 0 w)))
    (hFrame : ∀ t i, frame t i = toroidalRotation t (frame 0 i))
    (hDiff : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, DifferentiableAt ℝ chart (transverseSlice t w)) :
    let offsets := physicalFrameOffsets chart (fun t => chart (transverseSlice t 0)) frame
    ∀ᶠ w : Transverse in 𝓝 0, ∀ (t : ℝ) (i : Fin 3), meridionalOffsetsToroidal offsets t i w = 0 := by
  intro offsets
  have hDiff0 := hDiff.self_of_nhds
  filter_upwards [hDiff,referenceFrenetOffsets_eventually_constant hChart hFrame] with w hw hC t i
  have hAxis : DifferentiableAt ℝ (fun θ => chart (transverseSlice θ 0)) t :=
    (hDiff0 t).comp t (hasDerivAt_toroidalSliceLine t 0).differentiableAt
  have hFR : DifferentiableAt ℝ (fun θ => frame θ i) t := by
    rw [show (fun θ => frame θ i) = fun θ => toroidalRotation θ (frame 0 i) from
      funext fun θ => hFrame θ i]
    exact (hasDerivAt_toroidalRotation t (frame 0 i)).differentiableAt
  have hOff := physicalFrameOffsets_differentiableAt i w (hw t) hAxis hFR
  have hh := hOff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_toroidalSliceLine t w)
  have hEq : offsets i ∘ (fun θ : ℝ => transverseSlice θ w) =
      fun _ => meridionalOffsets offsets 0 i w := funext (fun θ => hC θ i)
  rw [hEq] at hh
  exact hh.unique (hasDerivAt_const _ _)

/-- Equivariance of the reference chart and magnetic field makes the
radial covariant coefficient angularly constant. The non-axis radial
row determines it, and continuity gives the value on the axis. -/
theorem referenceBeta_eventually_constant
    {chart : Transverse × ℝ → Vec3 ℝ} {B : Vec3 ℝ → Vec3 ℝ} {beta : Transverse × ℝ → ℝ}
    {physical : Set (Vec3 ℝ)} {scale : ℝ}
    (hScale : scale ≠ 0)
    (hSymm : ToroidallyEquivariantOn B physical)
    (hMap : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, chart (w,t) ∈ physical)
    (hEq : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, chart (w,t) = toroidalRotation t (chart (w,0)))
    (hDiff : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, DifferentiableAt ℝ chart (w,t))
    (hCov : ∀ᶠ w : Transverse in 𝓝 0, w ≠ 0 → ∀ t : ℝ,
      B (chart (w,t)) ⬝ᵥ fderiv ℝ chart (w,t) (w,0) = beta (w,t) * (scale*(w 0^2+w 1^2)))
    (hBeta : ∀ t : ℝ, ContinuousAt (fun w : Transverse => beta (w,t)) 0) :
    ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, beta (w,t) = beta (w,0) := by
  have hPunctured : ∀ᶠ w : Transverse in 𝓝 0, w ≠ 0 → ∀ t : ℝ, beta (w,t) = beta (w,0) := by
    filter_upwards [hMap,hEq,eventually_eventually_nhds.mpr hEq,hDiff,hCov] with w hMem hPos hLocal hD hC hw t
    let L := ContinuousLinearMap.inl ℝ Transverse ℝ
    have hSlice (θ : ℝ) : HasFDerivAt (fun v : Transverse => (v,θ)) L w := by
      simpa only [L,ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
        (ContinuousLinearMap.inl ℝ Transverse ℝ).hasFDerivAt.add_const ((0 : Transverse),θ)
    have hChart (θ : ℝ) : HasFDerivAt (fun v : Transverse => chart (v,θ))
        ((fderiv ℝ chart (w,θ)).comp L) w :=
      (hD θ).hasFDerivAt.comp w (hSlice θ)
    let R := toroidalRotationCLM t
    have hRot : (fun v : Transverse => chart (v,t)) =ᶠ[𝓝 w]
        R ∘ fun v => chart (v,0) := by
      filter_upwards [hLocal] with v hv
      simpa only [R,Function.comp_apply,toroidalRotationCLM_apply] using hv t
    have hDeriv := (hChart t).unique ((R.hasFDerivAt.comp w (hChart 0)).congr_of_eventuallyEq hRot)
    have hDq : fderiv ℝ chart (w,t) (w,0) = toroidalRotation t (fderiv ℝ chart (w,0) (w,0)) := by
      have h := congrArg (fun A : Transverse →L[ℝ] Vec3 ℝ => A w) hDeriv
      change fderiv ℝ chart (w,t) (w,0) = R (fderiv ℝ chart (w,0) (w,0)) at h
      simpa only [R,toroidalRotationCLM_apply] using h
    have hBq : B (chart (w,t)) = toroidalRotation t (B (chart (w,0))) := by
      apply Eq.trans (congrArg B (hPos t))
      exact hSymm t (chart (w,0)) (hMem 0) (hPos t ▸ hMem t)
    have hRow := hC hw t
    rw [hBq,hDq,toroidalRotation_dot,hC hw 0] at hRow
    have hRadius : w 0^2+w 1^2 ≠ 0 := by
      intro hz
      have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 1)]
      have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0)]
      exact hw (by ext j; fin_cases j <;> assumption)
    exact (mul_right_cancel₀ (mul_ne_zero hScale hRadius) hRow).symm
  have hAxis (t : ℝ) : beta (0,t) = beta (0,0) := by
    let v := fun r : ℝ => r • transverseBasis 0
    have hv : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (0 : Transverse)) := by
      have hC : ContinuousAt v 0 := by dsimp [v]; fun_prop
      simpa only [v,zero_smul] using hC.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hE : (fun r : ℝ => beta (v r,t)) =ᶠ[𝓝[>] (0 : ℝ)] fun r => beta (v r,0) := by
      have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
      filter_upwards [hv.eventually hPunctured,hPos] with r hr hp
      apply hr ?_ t
      intro h
      have h0 : r = 0 := by
        simpa [v,transverseBasis] using congrArg (fun w : Transverse => w 0) h
      exact hp.ne' h0
    exact tendsto_nhds_unique_of_eventuallyEq ((hBeta t).tendsto.comp hv)
      ((hBeta 0).tendsto.comp hv) hE
  filter_upwards [hPunctured] with w hw t
  by_cases h : w = 0
  · simpa only [h] using hAxis t
  · exact hw h t

/-- The physical radial row is obtained from the original Boozer
covector on any regular positive-radius disk label. -/
theorem boozerCovariant_radial_of_polar
    {X B : Vec3 ℝ → Vec3 ℝ} {I G : ℝ → ℝ} {beta χ r : Vec3 ℝ → ℝ} {B₀ : ℝ}
    (w : Transverse) (t : ℝ) (hOff : w 0^2+w 1^2 ≠ 0)
    (hχ : DifferentiableAt ℝ χ (transverseSlice t w))
    (hPolar : ∀ᶠ a : Vec3 ℝ in 𝓝 (transverseSlice t w),
      a 0 = r a * Real.cos (χ a) ∧ a 1 = r a * Real.sin (χ a))
    (hCov : ∀ x : Vec3 ℝ, let a := transverseSlice t w
      B (X a) ⬝ᵥ fderiv ℝ X a x =
        boozerOneForm (diskPsi B₀) (localBoozerTheta 0 χ) (fun p => p 2) beta I G a x) :
    let a := transverseSlice t w
    B (X a) ⬝ᵥ fderiv ℝ X a (transverseSlice 0 w) =
      beta a * (B₀*(w 0^2+w 1^2)) := by
  intro a
  have hq : a 0^2+a 1^2 ≠ 0 := by simpa [a,transverseSlice_coordinates] using hOff
  have h := hCov (transverseSlice 0 w)
  change B (X a) ⬝ᵥ fderiv ℝ X a (transverseSlice 0 w) = _ at h
  rw [h]
  unfold boozerOneForm
  rw [fderiv_localBoozerTheta a _ 0 hχ hq hPolar, fderiv_diskPhi, fderiv_diskPsi]
  rw [show transverseSlice 0 w 2 = 0 by rw [transverseSlice_coordinates]; rfl]
  simp only [a,transverseSlice_coordinates,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,add_zero,← pow_two]
  ring

/-- Nonzero physical toroidal momentum along the reference circle gives
nonzero momentum on a common disk neighborhood, by angular compactness. -/
theorem referenceMomentum_eventually_ne_zero
    {chart : Transverse × ℝ → Vec3 ℝ} {B : Vec3 ℝ → Vec3 ℝ}
    (hPeriod : ∀ w : Transverse, Function.Periodic (fun t => chart (w,t)) (2*Real.pi))
    (hC : ∀ t : ℝ, ContinuousAt (toroidalMagneticMomentum B ∘ chart) (0,t))
    (hAxis : ∀ t : ℝ, toroidalMagneticMomentum B (chart (0,t)) ≠ 0) :
    ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, toroidalMagneticMomentum B (chart (w,t)) ≠ 0 := by
  apply Vacuum.eventually_forall_of_periodic (P := 2*Real.pi) (x₀ := 0)
    (predicate := fun p : Transverse × ℝ => toroidalMagneticMomentum B (chart p) ≠ 0) (by positivity)
  · intro w t
    change (toroidalMagneticMomentum B (chart (w,t+2*Real.pi)) ≠ 0) =
      (toroidalMagneticMomentum B (chart (w,t)) ≠ 0)
    have h : chart (w,t+2*Real.pi) = chart (w,t) := hPeriod w t
    rw [h]
  · intro t
    exact (hC t).eventually (isOpen_ne.mem_nhds (hAxis t))

/-- The covariant toroidal coefficient equals the physical momentum
on the normalized axis because its actual angular tangent is the
generator of a unit-speed Cartesian rotation. -/
theorem referenceCovariantSpeed_eq_one
    {chart : Transverse × ℝ → Vec3 ℝ} {B : Vec3 ℝ → Vec3 ℝ} {G : ℝ}
    (hChart : DifferentiableAt ℝ chart (0,0))
    (hAxis : ∀ t : ℝ, chart (0,t) = toroidalRotation t (chart (0,0)))
    (hCov : B (chart (0,0)) ⬝ᵥ fderiv ℝ chart (0,0) (0,1) = G)
    (hNZ : toroidalMagneticMomentum B (chart (0,0)) ≠ 0) :
    G / toroidalMagneticMomentum B (chart (0,0)) = 1 := by
  have hLine : HasDerivAt (fun t : ℝ => ((0 : Transverse),t)) (0,1) 0 :=
    (hasDerivAt_const 0 (0 : Transverse)).prodMk (hasDerivAt_id (0 : ℝ))
  have hD : HasDerivAt (fun t : ℝ => chart (0,t)) (fderiv ℝ chart (0,0) (0,1)) 0 :=
    hChart.hasFDerivAt.comp_hasDerivAt 0 hLine
  have hRot : HasDerivAt (fun t : ℝ => chart (0,t)) (toroidalRotationVector (chart (0,0))) 0 := by
    rw [funext hAxis]
    simpa only [toroidalRotation_zero] using hasDerivAt_toroidalRotation 0 (chart (0,0))
  rw [hD.unique hRot] at hCov
  rw [← hCov,show (B (chart (0,0)) ⬝ᵥ toroidalRotationVector (chart (0,0))) =
    toroidalMagneticMomentum B (chart (0,0)) from rfl,div_self hNZ]

/-- The original contravariant equation and orientation of the reference
circle imply nonzero physical toroidal momentum on the entire axis. -/
theorem referenceAxisMomentum_ne_zero_of_contravariant
    {chart : Transverse × ℝ → Vec3 ℝ} {B : Vec3 ℝ → Vec3 ℝ} {scale : ℝ}
    (hAxis : ∀ t : ℝ, chart (0,t) = toroidalRotation t (chart (0,0)))
    (hRadius : chart (0,0) 0^2+chart (0,0) 1^2 ≠ 0)
    (hChart : ∀ t : ℝ, DifferentiableAt ℝ chart (0,t))
    (hContra : ∀ t : ℝ, fderiv ℝ chart (0,t) (0,1) = scale • B (chart (0,t))) :
    ∀ t : ℝ, toroidalMagneticMomentum B (chart (0,t)) ≠ 0 := by
  intro t
  have hLine : HasDerivAt (fun θ : ℝ => ((0 : Transverse),θ)) (0,1) t :=
    (hasDerivAt_const t (0 : Transverse)).prodMk (hasDerivAt_id t)
  have hd : HasDerivAt (fun θ : ℝ => chart (0,θ)) (fderiv ℝ chart (0,t) (0,1)) t :=
    (hChart t).hasFDerivAt.comp_hasDerivAt t hLine
  have hr : HasDerivAt (fun θ : ℝ => chart (0,θ)) (toroidalRotationVector (chart (0,t))) t := by
    rw [hAxis t,funext hAxis]
    exact hasDerivAt_toroidalRotation t (chart (0,0))
  have hEq : toroidalRotationVector (chart (0,t)) = scale • B (chart (0,t)) :=
    (hd.unique hr).symm.trans (hContra t)
  have hRad : chart (0,t) 0^2+chart (0,t) 1^2 = chart (0,0) 0^2+chart (0,0) 1^2 := by
    nth_rewrite 1 2 [hAxis t]
    simp [toroidalRotation]
    linear_combination (chart (0,0) 0^2+chart (0,0) 1^2)*Real.sin_sq_add_cos_sq t
  have hW : toroidalRotationVector (chart (0,t)) ≠ 0 := by
    intro hw
    have h0 := congrArg (fun v : Vec3 ℝ => v 1) hw
    have h1 := congrArg (fun v : Vec3 ℝ => v 0) hw
    have hR0 : chart (0,t) 0 = 0 := by simpa [toroidalRotationVector] using h0
    have hR1 : chart (0,t) 1 = 0 := by simpa [toroidalRotationVector] using h1
    exact hRadius (by simpa [hR0,hR1] using hRad.symm)
  have hScale : scale ≠ 0 := by
    intro hz
    exact hW (by simpa [hz] using hEq)
  have hB : B (chart (0,t)) ≠ 0 := by
    intro hz
    exact hW (by simpa [hz] using hEq)
  rw [toroidalMagneticMomentum,hEq,dotProduct_smul,smul_eq_mul]
  exact mul_ne_zero hScale (mt dotProduct_self_eq_zero.mp hB)

/-- Unit arclength speed and positive orientation fix the parameter
on a physical unit reference circle from its initial point. -/
theorem orientedUnitCircle_axis_parameterization
    {q : ℝ → Vec3 ℝ} (hDiff : Differentiable ℝ q)
    (hInit : q 0 = ![1,0,0]) (hRadius : ∀ t, q t 0^2+q t 1^2 = 1) (hPlane : ∀ t, q t 2 = 0)
    (hSpeed : ∀ t, deriv q t ⬝ᵥ deriv q t = 1)
    (hOrientation : ∀ t, 0 < toroidalRotationVector (q t) ⬝ᵥ deriv q t) :
    q = circleRadial := by
  have hODE (t : ℝ) : HasDerivAt q (toroidalRotationVector (q t)) t := by
    let s := toroidalRotationVector (q t) ⬝ᵥ deriv q t
    have hC (i : Fin 3) : HasDerivAt (fun θ => q θ i) (deriv q t i) t :=
      (hasDerivAt_pi.mp (hDiff t).hasDerivAt) i
    have hZ : deriv q t 2 = 0 := by
      have ht := hC 2
      rw [funext hPlane] at ht
      exact ht.unique (hasDerivAt_const _ _)
    have hOrth : q t 0 * deriv q t 0 + q t 1 * deriv q t 1 = 0 := by
      have h := ((hC 0).pow 2).add ((hC 1).pow 2)
      change HasDerivAt (fun θ => q θ 0 ^ 2+q θ 1 ^ 2) _ t at h
      rw [funext hRadius] at h
      have hz := h.unique (hasDerivAt_const t (1 : ℝ))
      norm_num at hz
      linarith
    have hS : s = -(q t 1)*(deriv q t 0) + q t 0*(deriv q t 1) := by
      simp [s,toroidalRotationVector,dotProduct,Fin.sum_univ_three]
    have hParallel : deriv q t = s • toroidalRotationVector (q t) := by
      ext i
      fin_cases i
      · change deriv q t 0 = s*(-q t 1)
        rw [hS]
        linear_combination q t 0 * hOrth - deriv q t 0 * hRadius t
      · change deriv q t 1 = s*(q t 0)
        rw [hS]
        linear_combination q t 1 * hOrth - deriv q t 1 * hRadius t
      · exact hZ.trans (mul_zero s).symm
    have hW : toroidalRotationVector (q t) ⬝ᵥ toroidalRotationVector (q t) = 1 := by
      simpa [toroidalRotationVector,dotProduct,Fin.sum_univ_three,pow_two,add_comm] using hRadius t
    have hUnit := hSpeed t
    rw [hParallel,smul_dotProduct,dotProduct_smul,hW,smul_eq_mul,smul_eq_mul,mul_one] at hUnit
    have h1 : s = 1 := by nlinarith [hOrientation t, hUnit]
    rw [← one_smul ℝ (toroidalRotationVector (q t)),← h1,← hParallel]
    exact (hDiff t).hasDerivAt
  funext t
  have h := Vacuum.pureToroidalReferenceLine_rotation hODE t
  rw [hInit] at h
  rw [h]
  ext i
  fin_cases i <;> simp [circleRadial]

/-- The actual Frenet basis of the positively oriented unit reference
circle rotates by the same Cartesian rotation as the chart. -/
theorem unitCircleFrenet_rotates (t : ℝ) (i : Fin 3) :
    ![curveAxisNormal circleRadial t,curveAxisBinormal circleRadial t,curveAxisTangent circleRadial t] i =
    toroidalRotation t
      (![curveAxisNormal circleRadial 0,curveAxisBinormal circleRadial 0,curveAxisTangent circleRadial 0] i) := by
  have hT : curveAxisTangent circleRadial = circleTangent := by
    funext θ
    have hSq : circleTangent θ ⬝ᵥ circleTangent θ = 1 := by
      simp [circleTangent,dotProduct,Fin.sum_univ_three]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    simp [curveAxisTangent,(hasDerivAt_circleRadial θ).deriv,unitCurveVector,curveVectorLength,hSq]
  have hN (θ : ℝ) : curveAxisNormal circleRadial θ = -circleRadial θ := by
    have hSq : (-circleRadial θ) ⬝ᵥ (-circleRadial θ) = 1 := by
      simp [circleRadial,dotProduct,Fin.sum_univ_three]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    simp [curveAxisNormal,hT,(hasDerivAt_circleTangent θ).deriv,unitCurveVector,curveVectorLength,hSq]
  have hB (θ : ℝ) : curveAxisBinormal circleRadial θ = basisPhi := by
    rw [curveAxisBinormal,hT,hN]
    ext j
    fin_cases j <;> simp [circleTangent,circleRadial,cross_apply,basisPhi]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hT,hN,hN,hB,hB]
  fin_cases i <;> apply funext <;> intro j <;> fin_cases j <;>
    simp [toroidalRotation,circleRadial,circleTangent,basisPhi]

end
end GarrenBoozer.Geometry
