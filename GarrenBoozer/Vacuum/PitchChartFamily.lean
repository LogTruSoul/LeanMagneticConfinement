import GarrenBoozer.Vacuum.ChartFamilyBounds

open Filter Topology

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

/-- A first spatial directional derivative along parameter-dependent
points and directions is differentiable for a jointly `C²` family. -/
theorem differentiableAt_familyDirectionalDerivative_along
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F} {q v : ℝ → E}
    (hf : ContDiffAt ℝ 2 f (0,q 0)) (hq : DifferentiableAt ℝ q 0) (hv : DifferentiableAt ℝ v 0) :
    DifferentiableAt ℝ (fun δ => fderiv ℝ (fun p => f (δ,p)) (q δ) (v δ)) 0 := by
  let g := fun δ : ℝ => (δ,q δ)
  let I := ContinuousLinearMap.inr ℝ ℝ E
  have hg : DifferentiableAt ℝ g 0 := differentiableAt_id.prodMk hq
  have hfd := (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
  have hReg := (hfd.comp 0 hg).clm_apply
    (show DifferentiableAt ℝ (fun δ => I (v δ)) 0 from I.differentiableAt.comp 0 hv)
  apply hReg.congr_of_eventuallyEq
  have hNear := hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))
  filter_upwards [hNear] with δ hd
  have hSlice : HasFDerivAt (fun p : E => (δ,p)) I (q δ) := by
    have he : (fun p : E => (δ,p)) = fun p => I p + (δ,0) := by funext p; simp [I]
    rw [he]
    exact I.hasFDerivAt.add_const (δ,0)
  have h := ((hd.differentiableAt (by norm_num)).hasFDerivAt.comp (q δ) hSlice).fderiv
  change fderiv ℝ (fun p => f (δ,p)) (q δ) = _ at h
  change fderiv ℝ (fun p => f (δ,p)) (q δ) (v δ) = _
  rw [h]
  rfl

/-- Exact contravariant field data at a point of a Cartesian Boozer chart
that has been expressed using a geometric toroidal angle. -/
structure GeometricContravariantAt (B : Vec3 ℝ) (chart : Transverse × ℝ → Vec3 ℝ)
    (R Z angle : Transverse × ℝ → ℝ) (a : Transverse × ℝ)
    (v : Transverse) (pitch T : ℝ) : Prop where
  chartRegular : DifferentiableAt ℝ chart a
  angleRegular : DifferentiableAt ℝ angle a
  radiusRegular : DifferentiableAt ℝ R (a.1,angle a)
  heightRegular : DifferentiableAt ℝ Z (a.1,angle a)
  position : chart =ᶠ[𝓝 a] fun p => R (p.1,angle p) • circleRadial (angle p) +
    Z (p.1,angle p) • basisPhi
  direction : fderiv ℝ chart a (pitch • v,1) = T • B

/-- On the axis the transverse pitch direction vanishes, so the geometric
angular derivative of the embedded axis is an actual magnetic tangent. -/
theorem axisTangency_of_geometricContravariant
    {B : Vec3 ℝ} {chart : Transverse × ℝ → Vec3 ℝ}
    {R Z angle : Transverse × ℝ → ℝ} {a : Transverse × ℝ} {pitch T : ℝ}
    (hData : GeometricContravariantAt B chart R Z angle a 0 pitch T)
    (hAngle : fderiv ℝ angle a (0,1) ≠ 0) :
    let t := angle a
    ∃ χ : ℝ, deriv (fun s => R (a.1,s) • circleRadial s + Z (a.1,s) • basisPhi) t = χ • B := by
  let t := angle a
  let ℓ := fderiv ℝ angle a (0,1)
  have hℓ : ℓ ≠ 0 := hAngle
  have hSlice : HasDerivAt (fun s : ℝ => (a.1,s)) ((0 : Transverse),(1 : ℝ)) t := by
    simpa using (hasDerivAt_const t a.1).prodMk (hasDerivAt_id t)
  have hRadius := hData.radiusRegular.hasFDerivAt.comp_hasDerivAt t hSlice
  have hHeight := hData.heightRegular.hasFDerivAt.comp_hasDerivAt t hSlice
  have hD := (hRadius.smul (hasDerivAt_circleRadial t)).add (hHeight.smul_const (basisPhi : Vec3 ℝ))
  have hVector := fderiv_geometricChart_coordinates (ξ := (0,1)) hData.chartRegular hData.angleRegular
    hData.radiusRegular hData.heightRegular hData.position
  have hT : fderiv ℝ chart a (0,1) = T • B := by simpa only [smul_zero] using hData.direction
  rw [hT] at hVector
  have hScale (L : (Transverse × ℝ) →L[ℝ] ℝ) : L (0,ℓ) = ℓ * L (0,1) := by
    rw [show ((0 : Transverse),ℓ) = ℓ • ((0 : Transverse),(1 : ℝ)) by simp, map_smul]
    rfl
  change T • B = R (a.1,t) • (ℓ • circleTangent t) +
    fderiv ℝ R (a.1,t) (0,ℓ) • circleRadial t +
    fderiv ℝ Z (a.1,t) (0,ℓ) • basisPhi at hVector
  rw [hScale,hScale] at hVector
  have hD' : deriv (fun s => R (a.1,s) • circleRadial s + Z (a.1,s) • basisPhi) t =
      R (a.1,t) • circleTangent t + fderiv ℝ R (a.1,t) (0,1) • circleRadial t +
      fderiv ℝ Z (a.1,t) (0,1) • basisPhi := hD.deriv
  have hDerivative : ℓ • deriv (fun s => R (a.1,s) • circleRadial s + Z (a.1,s) • basisPhi) t = T • B := by
    rw [hD']
    simp only [smul_add,smul_smul]
    simpa only [smul_smul,mul_comm (R (a.1,t)) ℓ] using hVector.symm
  refine ⟨T/ℓ,?_⟩
  have h := congrArg (fun x : Vec3 ℝ => ℓ⁻¹ • x) hDerivative
  simpa only [smul_smul,inv_mul_cancel₀ hℓ,one_smul,div_eq_mul_inv,mul_comm ℓ⁻¹ T] using h

/-- The geometric contravariant direction produces the projected radial
equation used by the periodic fixed-coordinate bound. The coefficients
are the actual angular speed, radial directional derivative and Boozer
scale. Their parameter derivatives use finite joint `C²` only. -/
theorem radialPitchAt_of_geometricContravariant
    {B : ℝ × Vec3 ℝ → Vec3 ℝ} {chart : ℝ × (Transverse × ℝ) → Vec3 ℝ}
    {ρ ζ angle : ℝ × (Transverse × ℝ) → ℝ} {label T : ℝ × ℝ → ℝ}
    {pitch : ℝ → ℝ} {pitchVariation : ℝ} {w v : Transverse} {profile : Transverse → ℝ}
    (hPitch : HasDerivAt pitch pitchVariation 0) (hPitch0 : pitch 0 = 0)
    (hTreg : ∀ t, DifferentiableAt ℝ (fun δ => T (δ,t)) 0)
    (hT0 : ∀ t, T (0,t) = (meridionalRadius w)^2)
    (hLabel : ∀ t, DifferentiableAt ℝ (fun δ => label (δ,t)) 0)
    (hAngle : ∀ t, ContDiffAt ℝ 2 angle (0,(w,label (0,t))))
    (hRad : ∀ t, ContDiffAt ℝ 2 ρ (0,(w,t)))
    (hReferenceSection : ∀ t, (fun a => ρ (0,(a,t))) =ᶠ[𝓝 w] profile)
    (hSlope : ∀ t, fderiv ℝ (fun a => angle (0,a)) (w,label (0,t)) (0,1) = 1)
    (hGeometry : ∀ t, ∀ᶠ δ in 𝓝 0,
      let a := (w,label (δ,t))
      angle (δ,a) = t ∧ GeometricContravariantAt
        (B (δ,circularLinePosition (fun p => ρ (p.1,(w,p.2))) (fun p => ζ (p.1,(w,p.2))) δ t))
        (fun p => chart (δ,p)) (fun p => ρ (δ,p)) (fun p => ζ (δ,p)) (fun p => angle (δ,p))
        a v (pitch δ) (T (δ,t))) :
    let R := fun p : ℝ × ℝ => ρ (p.1,(w,p.2))
    let Z := fun p : ℝ × ℝ => ζ (p.1,(w,p.2))
    let speed := fun p : ℝ × ℝ => fderiv ℝ (fun a => angle (p.1,a)) (w,label p) (pitch p.1 • v,1)
    let scale := fun p : ℝ × ℝ => T p / speed p
    let poloidal := fun p : ℝ × ℝ => fderiv ℝ (fun a => ρ (p.1,a)) (w,p.2) (v,0) / speed p
    RadialPitchAt B w R Z scale poloidal pitch pitchVariation (fun a t => ρ (0,(a,t))) profile v := by
  let R := fun p : ℝ × ℝ => ρ (p.1,(w,p.2))
  let Z := fun p : ℝ × ℝ => ζ (p.1,(w,p.2))
  let speed := fun p : ℝ × ℝ => fderiv ℝ (fun a => angle (p.1,a)) (w,label p) (pitch p.1 • v,1)
  have hSpeed0 (t : ℝ) : speed (0,t) = 1 := by simpa [speed,hPitch0] using hSlope t
  have hSpeedN (t : ℝ) : speed (0,t) ≠ 0 := by rw [hSpeed0]; norm_num
  have hSpeedReg (t : ℝ) : DifferentiableAt ℝ (fun δ => speed (δ,t)) 0 := by
    have hQ : DifferentiableAt ℝ (fun δ => (w,label (δ,t))) 0 :=
      (differentiableAt_const w).prodMk (hLabel t)
    have hV : DifferentiableAt ℝ (fun δ => (pitch δ • v,(1 : ℝ))) 0 :=
      (hPitch.differentiableAt.smul_const v).prodMk (differentiableAt_const 1)
    exact differentiableAt_familyDirectionalDerivative_along (hAngle t) hQ hV
  have hPoloidalReg (t : ℝ) :
      DifferentiableAt ℝ (fun δ => fderiv ℝ (fun a => ρ (δ,a)) (w,t) (v,0)) 0 :=
    differentiableAt_familyDirectionalDerivative_along (hRad t) (differentiableAt_const _) (differentiableAt_const _)
  have hPoloidal0 (t : ℝ) : fderiv ℝ (fun a => ρ (0,a)) (w,t) (v,0) / speed (0,t) =
      fderiv ℝ (fun a => ρ (0,(a,t))) w v := by
    rw [hSpeed0,div_one]
    let I := ContinuousLinearMap.inl ℝ Transverse ℝ
    have hSlice : HasFDerivAt (fun a : Transverse => (a,t)) I w := by
      have he : (fun a : Transverse => (a,t)) = fun a => I a + (0,t) := by funext a; simp [I]
      rw [he]
      exact I.hasFDerivAt.add_const (0,t)
    have hρ : DifferentiableAt ℝ (fun a => ρ (0,a)) (w,t) := by
      exact ((hRad t).differentiableAt (by norm_num)).comp (w,t) (by fun_prop)
    have he := (hρ.hasFDerivAt.comp w hSlice).fderiv
    exact (congrArg (fun L : Transverse →L[ℝ] ℝ => L v) he).symm
  refine ⟨hPitch,hPitch0,fun t => (hTreg t).div (hSpeedReg t) (hSpeedN t),?_,
    fun t => (hPoloidalReg t).div (hSpeedReg t) (hSpeedN t),hPoloidal0,hReferenceSection,?_⟩
  · intro t
    change T (0,t) / speed (0,t) = _
    rw [hSpeed0,div_one,hT0]
  intro t
  have hNotZero := (hSpeedReg t).continuousAt.eventually_ne (hSpeedN t)
  filter_upwards [hGeometry t,hNotZero] with δ hGeo hω
  obtain ⟨hAngleEq,hData⟩ := hGeo
  have hProj := meridionalPitchProjection_of_contravariant hData.chartRegular hData.angleRegular
    hData.radiusRegular hData.heightRegular hData.position hData.direction hω
  dsimp only at hProj
  rw [hAngleEq] at hProj
  have hSlice : HasDerivAt (fun σ : ℝ => (w,σ)) ((0 : Transverse),(1 : ℝ)) t := by
    simpa using (hasDerivAt_const t w).prodMk (hasDerivAt_id t)
  have hDiff : DifferentiableAt ℝ (fun p => ρ (δ,p)) (w,t) := hAngleEq ▸ hData.radiusRegular
  have hDeriv := (hDiff.hasFDerivAt.comp_hasDerivAt t hSlice).deriv
  change deriv (fun σ => R (δ,σ)) t = fderiv ℝ (fun p => ρ (δ,p)) (w,t) (0,1) at hDeriv
  change deriv (fun σ => R (δ,σ)) t + pitch δ *
    (fderiv ℝ (fun p => ρ (δ,p)) (w,t) (v,0) / speed (δ,t)) = _
  rw [hDeriv]
  exact hProj.1

end GarrenBoozer.Vacuum
