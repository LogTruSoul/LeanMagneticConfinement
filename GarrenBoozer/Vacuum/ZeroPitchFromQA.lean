import GarrenBoozer.Vacuum.NormalizeBoozerCoordinates

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

private theorem poloidalGenerator_vertical (r : ℝ) :
    poloidalGenerator (r • transverseBasis 1) = (-r) • transverseBasis 0 := by
  ext i
  fin_cases i <;> simp [poloidalGenerator,transverseBasis]

private theorem transverseBasis_vertical_coordinates (r : ℝ) :
    (r • transverseBasis 1) 0 = 0 ∧ (r • transverseBasis 1) 1 = r := by
  simp [transverseBasis]

/-- A continuous flux-radial pitch that annihilates the poloidal derivative
of a regular strength profile with nonzero first radial slope is zero
on a transverse neighborhood. -/
theorem fluxRadialPitch_eq_zero_of_stationary_strength {b : Transverse → ℝ} {rate : ℝ → ℝ}
    (hB : ContDiffAt ℝ 1 b 0) (hSlope : fderiv ℝ b 0 (transverseBasis 0) ≠ 0)
    (hRate : ContinuousAt rate 0)
    (hStationary : ∀ᶠ w : Transverse in 𝓝 0,
      rate (w 0 ^ 2 + w 1 ^ 2) * fderiv ℝ b w (poloidalGenerator w) = 0) :
    ∀ᶠ w : Transverse in 𝓝 0, rate (w 0 ^ 2 + w 1 ^ 2) = 0 := by
  let e : Transverse := transverseBasis 0
  let lift := fun r : ℝ => r • transverseBasis 1
  have hLift : Tendsto lift (𝓝 0) (𝓝 0) := by
    have hC : ContinuousAt lift 0 := by dsimp [lift]; fun_prop
    simpa only [zero_smul,lift] using hC.tendsto
  have hBD := (hB.fderiv_right (by norm_num : (0 : WithTop ℕ∞)+1 ≤ 1)).continuousAt
  have hEval : ContinuousAt (fun w => fderiv ℝ b w e) 0 := hBD.clm_apply continuousAt_const
  have hNonzero : ∀ᶠ w : Transverse in 𝓝 0, fderiv ℝ b w e ≠ 0 :=
    hEval.eventually (isOpen_ne.mem_nhds hSlope)
  have hPunctured : ∀ᶠ r : ℝ in 𝓝 0, r ≠ 0 → rate (r^2) = 0 := by
    filter_upwards [hLift.eventually hStationary,hLift.eventually hNonzero] with r hEq hNZ hr
    have hCoord := transverseBasis_vertical_coordinates r
    change rate ((lift r) 0 ^ 2 + (lift r) 1 ^ 2) * fderiv ℝ b (lift r) (poloidalGenerator (lift r)) = 0 at hEq
    dsimp only [lift] at hEq
    rw [hCoord.1,hCoord.2,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_add,
      poloidalGenerator_vertical,map_smul] at hEq
    apply (mul_eq_zero.mp hEq).resolve_right
    exact mul_ne_zero (neg_ne_zero.mpr hr) hNZ
  have hZero : rate 0 = 0 := by
    by_contra h
    have hc : ContinuousAt (fun r : ℝ => rate (r^2)) 0 := by
      have hPow : ContinuousAt (fun r : ℝ => r^2) 0 := continuousAt_id.pow 2
      have hRate' : ContinuousAt rate ((0 : ℝ)^2) := by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hRate
      exact ContinuousAt.comp (f := fun r : ℝ => r^2) (x := (0 : ℝ)) hRate' hPow
    have hn : ∀ᶠ r : ℝ in 𝓝 0, rate (r^2) ≠ 0 :=
      hc.eventually (isOpen_ne.mem_nhds (by simpa using h))
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hPunctured.and hn)
    have hInside : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
      linarith
    exact (hBall hInside).2 ((hBall hInside).1 (by linarith))
  have hRad : Tendsto (fun w : Transverse => Real.sqrt (w 0^2+w 1^2)) (𝓝 0) (𝓝 0) := by
    let sqRadius := fun w : Transverse => w 0^2+w 1^2
    have hSq : Continuous sqRadius := by
      dsimp only [sqRadius]
      exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).continuous).pow 2).add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).continuous).pow 2)
    have hSq0 : sqRadius 0 = 0 := by simp [sqRadius]
    have ht := (Real.continuous_sqrt.comp hSq).continuousAt (x := (0 : Transverse)).tendsto
    rwa [Function.comp_apply,hSq0,Real.sqrt_zero] at ht
  filter_upwards [hRad.eventually hPunctured] with w hw
  have hSq := Real.sq_sqrt (show 0 ≤ w 0^2+w 1^2 by positivity)
  rw [← hSq]
  by_cases h : Real.sqrt (w 0^2+w 1^2) = 0
  · rw [h,zero_pow (by norm_num : (2 : ℕ) ≠ 0),hZero]
  · exact hw h

/-- In a quasi-axisymmetric circular reference, the exact Boozer direction
has zero radial derivative because its Cartesian image is a toroidal
rotation. This proves stationarity of the original transverse strength
profile before any reference relabeling. -/
theorem stationary_reference_radius_of_QA {chart : Transverse × ℝ → Vec3 ℝ} {rate : ℝ → ℝ}
    (hChart : ∀ᶠ w : Transverse in 𝓝 0, DifferentiableAt ℝ chart (w,0))
    (hQA : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, diskPsi 2 (chart (w,t)) = diskPsi 2 (chart (w,0)))
    (hRotation : ∀ᶠ w : Transverse in 𝓝 0,
      fderiv ℝ chart (w,0) (rate (w 0^2+w 1^2) • poloidalGenerator w,1) =
        ![-chart (w,0) 1,chart (w,0) 0,0]) :
    ∀ᶠ w : Transverse in 𝓝 0, rate (w 0^2+w 1^2) *
      fderiv ℝ (fun v : Transverse => diskPsi 2 (chart (v,0))) w (poloidalGenerator w) = 0 := by
  let b := fun v : Transverse => diskPsi 2 (chart (v,0))
  let P := ContinuousLinearMap.fst ℝ Transverse ℝ
  filter_upwards [hChart,hRotation,eventually_eventually_nhds.2 hQA] with w hc hrot hNear
  have hΨ := (contDiff_diskPsi 2).differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hB : DifferentiableAt ℝ b w :=
    (hΨ _).comp w (hc.comp w (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ))))
  have hD := ((hΨ (chart (w,0))).hasFDerivAt.comp (w,0) hc.hasFDerivAt).fderiv
  have hC : diskPsi 2 ∘ chart =ᶠ[𝓝 (w,0)] b ∘ P :=
    (continuous_fst.continuousAt.tendsto.eventually hNear).mono (fun p hp => hp p.2)
  have hE : fderiv ℝ (diskPsi 2 ∘ chart) (w,0) = fderiv ℝ (b ∘ P) (w,0) := hC.fderiv_eq
  rw [hD,(hB.hasFDerivAt.comp (w,0) P.hasFDerivAt).fderiv] at hE
  have hScalar := congrArg (fun L : Transverse × ℝ →L[ℝ] ℝ =>
    L (rate (w 0^2+w 1^2) • poloidalGenerator w,1)) hE
  simp only [ContinuousLinearMap.comp_apply] at hScalar
  rw [hrot,fderiv_diskPsi] at hScalar
  change 2 * (chart (w,0) 0 * (-chart (w,0) 1) + chart (w,0) 1 * chart (w,0) 0) =
    fderiv ℝ b w (rate (w 0^2+w 1^2) • poloidalGenerator w) at hScalar
  rw [map_smul] at hScalar
  change _ = rate (w 0^2+w 1^2) * fderiv ℝ b w (poloidalGenerator w) at hScalar
  calc
    _ = 2 * (chart (w,0) 0 * (-chart (w,0) 1) + chart (w,0) 1 * chart (w,0) 0) := hScalar.symm
    _ = 0 := by ring

/-- A reference chart with the quasi-axisymmetric radius profile and the
actual toroidal contravariant direction has zero reference pitch near the
axis. The radial slope can be checked using the strength normalization. -/
theorem referencePitch_eq_zero_of_axisymmetric_radius {chart : Transverse × ℝ → Vec3 ℝ} {rate : ℝ → ℝ}
    (hC : ContDiffAt ℝ 1 chart (0,0)) (hRate : ContinuousAt rate 0)
    (hSlope : fderiv ℝ (fun w : Transverse => diskPsi 2 (chart (w,0))) 0 (transverseBasis 0) ≠ 0)
    (hQA : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, diskPsi 2 (chart (w,t)) = diskPsi 2 (chart (w,0)))
    (hRotation : ∀ᶠ w : Transverse in 𝓝 0,
      fderiv ℝ chart (w,0) (rate (w 0^2+w 1^2) • poloidalGenerator w,1) =
        ![-chart (w,0) 1,chart (w,0) 0,0]) :
    ∀ᶠ w : Transverse in 𝓝 0, rate (w 0^2+w 1^2) = 0 := by
  let slice := fun w : Transverse => (w,(0 : ℝ))
  have hs : ContDiff ℝ 1 slice := contDiff_id.prodMk contDiff_const
  have hRegular : ∀ᶠ w : Transverse in 𝓝 0, DifferentiableAt ℝ chart (w,0) :=
    (hs.continuous.continuousAt.tendsto.eventually (hC.eventually (by norm_num))).mono
      (fun _ ha => ha.differentiableAt (by norm_num))
  have hDisk : ContDiff ℝ 1 (diskPsi 2) := (contDiff_diskPsi 2).of_le (by norm_num)
  have hb := hDisk.contDiffAt.comp (0 : Transverse) (hC.comp (0 : Transverse) hs.contDiffAt)
  exact fluxRadialPitch_eq_zero_of_stationary_strength hb hSlope hRate
    (stationary_reference_radius_of_QA hRegular hQA hRotation)

/-- Squared Cartesian radius, as a disk quadratic, determines the physical
norm of the exact toroidal reference field. -/
theorem cartesianToroidalReference_measured_strength (q : Vec3 ℝ) (hq : diskPsi 2 q ≠ 0) :
    Real.sqrt (cartesianToroidalReference q ⬝ᵥ cartesianToroidalReference q) =
      (Real.sqrt (diskPsi 2 q))⁻¹ := by
  let Q := q 0 ^ 2 + q 1 ^ 2
  have hQ : diskPsi 2 q = Q := by unfold diskPsi Q; ring
  have hNZ : Q ≠ 0 := hQ ▸ hq
  have hNorm : cartesianToroidalReference q ⬝ᵥ cartesianToroidalReference q = Q⁻¹ := by
    unfold cartesianToroidalReference
    change (Q⁻¹ • ![-q 1,q 0,0]) ⬝ᵥ (Q⁻¹ • ![-q 1,q 0,0]) = Q⁻¹
    rw [smul_dotProduct,dotProduct_smul]
    have hDot : (![-q 1,q 0,0] : Vec3 ℝ) ⬝ᵥ ![-q 1,q 0,0] = Q := by
      simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
      change (-q 1) * (-q 1) + q 0 * q 0 + 0 * 0 = Q
      unfold Q
      ring
    rw [hDot,smul_eq_mul,smul_eq_mul,inv_mul_cancel₀ hNZ,mul_one]
  rw [hNorm,hQ,Real.sqrt_inv]

/-- At positive radius, an angularly constant toroidal field strength is
equivalent to an angularly constant squared radius. -/
theorem diskPsi_eq_of_reference_strength_eq {p q : Vec3 ℝ} (hp : diskPsi 2 p ≠ 0) (hq : diskPsi 2 q ≠ 0)
    (hEq : Real.sqrt (cartesianToroidalReference p ⬝ᵥ cartesianToroidalReference p) =
      Real.sqrt (cartesianToroidalReference q ⬝ᵥ cartesianToroidalReference q)) : diskPsi 2 p = diskPsi 2 q := by
  rw [cartesianToroidalReference_measured_strength p hp,
    cartesianToroidalReference_measured_strength q hq] at hEq
  have hSq := congrArg (fun r : ℝ => r^2) (inv_injective hEq)
  have hNonnegative (a : Vec3 ℝ) : 0 ≤ diskPsi 2 a := by unfold diskPsi; positivity
  simpa only [Real.sq_sqrt (hNonnegative p),Real.sq_sqrt (hNonnegative q)] using hSq

/-- A nonzero first coefficient of the actual reference strength implies
the nonzero radial slope used in the zero-pitch argument. -/
theorem referenceRadius_slope_ne_zero_of_measured_strength {chart : Transverse × ℝ → Vec3 ℝ}
    (hC : DifferentiableAt ℝ chart (0,0)) (hRadius : 0 < diskPsi 2 (chart (0,0)))
    (hStrengthSlope : fderiv ℝ (fun w : Transverse =>
      let b := cartesianToroidalReference (chart (w,0)); Real.sqrt (b ⬝ᵥ b)) 0 (transverseBasis 0) ≠ 0) :
    fderiv ℝ (fun w : Transverse => diskPsi 2 (chart (w,0))) 0 (transverseBasis 0) ≠ 0 := by
  let radius := fun w : Transverse => diskPsi 2 (chart (w,0))
  let strength := fun w : Transverse =>
    let b := cartesianToroidalReference (chart (w,0)); Real.sqrt (b ⬝ᵥ b)
  let s := fun y : ℝ => (Real.sqrt y)⁻¹
  have hΨ := (contDiff_diskPsi 2).differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hRad : DifferentiableAt ℝ radius 0 := (hΨ _).comp (0 : Transverse)
    (hC.comp (0 : Transverse) (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ))))
  have hNZ : ∀ᶠ w in 𝓝 (0 : Transverse), radius w ≠ 0 :=
    hRad.continuousAt.eventually (isOpen_ne.mem_nhds hRadius.ne')
  have hPt : strength =ᶠ[𝓝 (0 : Transverse)] s ∘ radius :=
    hNZ.mono (fun w hw => cartesianToroidalReference_measured_strength (chart (w,0)) hw)
  have hS : DifferentiableAt ℝ s (radius 0) :=
    (differentiableAt_id.sqrt hRadius.ne').inv (Real.sqrt_pos.2 hRadius).ne'
  have hEq : fderiv ℝ strength 0 = fderiv ℝ (s ∘ radius) 0 := hPt.fderiv_eq
  intro hZero
  apply hStrengthSlope
  change fderiv ℝ strength 0 (transverseBasis 0) = 0
  rw [hEq,(hS.hasFDerivAt.comp (0 : Transverse) hRad.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,show fderiv ℝ radius 0 (transverseBasis 0) = 0 from hZero,map_zero]

/-- A quasi-axisymmetric actual reference strength with nonzero radial
slope forces the original relative pitch to vanish. No integer rotation
of these reference labels is needed. -/
theorem referencePitch_eq_zero_of_QA_strength {chart : Transverse × ℝ → Vec3 ℝ} {rate : ℝ → ℝ}
    (hC : ContDiffAt ℝ 1 chart (0,0)) (hRate : ContinuousAt rate 0)
    (hRadius : 0 < diskPsi 2 (chart (0,0)))
    (hSlope : fderiv ℝ (fun w : Transverse =>
      let b := cartesianToroidalReference (chart (w,0)); Real.sqrt (b ⬝ᵥ b)) 0 (transverseBasis 0) ≠ 0)
    (hQA : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let q := chart (w,t)
      let b := cartesianToroidalReference q
      let b₀ := cartesianToroidalReference (chart (w,0))
      diskPsi 2 q ≠ 0 ∧ Real.sqrt (b ⬝ᵥ b) = Real.sqrt (b₀ ⬝ᵥ b₀))
    (hRotation : ∀ᶠ w : Transverse in 𝓝 0,
      fderiv ℝ chart (w,0) (rate (w 0^2+w 1^2) • poloidalGenerator w,1) =
        ![-chart (w,0) 1,chart (w,0) 0,0]) :
    ∀ᶠ w : Transverse in 𝓝 0, rate (w 0^2+w 1^2) = 0 := by
  apply referencePitch_eq_zero_of_axisymmetric_radius hC hRate
    (referenceRadius_slope_ne_zero_of_measured_strength (hC.differentiableAt (by norm_num)) hRadius hSlope) _ hRotation
  filter_upwards [hQA] with w hw t
  exact diskPsi_eq_of_reference_strength_eq (hw t).1 (hw 0).1 (hw t).2

end GarrenBoozer.Vacuum
