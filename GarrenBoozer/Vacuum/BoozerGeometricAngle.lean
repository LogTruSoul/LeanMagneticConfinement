import GarrenBoozer.Vacuum.FixedLabelTransport
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open Filter Topology

namespace GarrenBoozer.Vacuum

open Geometry Matrix

noncomputable def radialInFrame (t : ℝ) (q : Vec3 ℝ) : ℝ :=
  Real.cos t * q 0 + Real.sin t * q 1

noncomputable def tangentialInFrame (t : ℝ) (q : Vec3 ℝ) : ℝ :=
  -Real.sin t * q 0 + Real.cos t * q 1

/-- The positive radial half-plane admits the arctangent branch of the
geometric cylindrical angle. -/
theorem cartesian_eq_angularFrame {q : Vec3 ℝ} {t : ℝ} (hx : 0 < radialInFrame t q) :
    let x := radialInFrame t q
    let y := tangentialInFrame t q
    Real.sqrt (x^2+y^2) • circleRadial (t + Real.arctan (y/x)) + q 2 • basisPhi = q := by
  let x := radialInFrame t q
  let y := tangentialInFrame t q
  let r := Real.sqrt (x^2+y^2)
  have hx' : 0 < x := hx
  have hr : r = x * Real.sqrt (1+(y/x)^2) := by
    change Real.sqrt (x^2+y^2) = _
    rw [show x^2+y^2 = x^2*(1+(y/x)^2) by field_simp [hx'.ne'],
      Real.sqrt_mul (sq_nonneg x),Real.sqrt_sq hx.le]
  have hW : 0 < 1+(y/x)^2 := by positivity
  have hCos : r * Real.cos (Real.arctan (y/x)) = x := by
    rw [Real.cos_arctan,hr]
    field_simp
  have hSin : r * Real.sin (Real.arctan (y/x)) = y := by
    rw [Real.sin_arctan,hr]
    field_simp [hx'.ne']
  change r • circleRadial (t + Real.arctan (y/x)) + q 2 • basisPhi = q
  symm
  ext i
  fin_cases i
  · change q 0 = r * Real.cos (t + Real.arctan (y/x)) + q 2 * 0
    simp only [mul_zero,add_zero,Real.cos_add]
    calc
      _ = Real.cos t * x - Real.sin t * y := by
        dsimp [x,y,radialInFrame,tangentialInFrame]
        linear_combination -(q 0) * Real.sin_sq_add_cos_sq t
      _ = _ := by linear_combination -Real.cos t * hCos + Real.sin t * hSin
  · change q 1 = r * Real.sin (t + Real.arctan (y/x)) + q 2 * 0
    simp only [mul_zero,add_zero,Real.sin_add]
    calc
      _ = Real.sin t * x + Real.cos t * y := by
        dsimp [x,y,radialInFrame,tangentialInFrame]
        linear_combination -(q 1) * Real.sin_sq_add_cos_sq t
      _ = _ := by linear_combination -Real.sin t * hCos - Real.cos t * hSin
  · simp [circleRadial,basisPhi]

/-- The invertible derivative of a change of toroidal angle that keeps the
family parameter fixed. -/
private noncomputable def angleDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] ℝ) (b : ℝ) (hb : b ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun := fun p => (p.1, a p.1 + b * p.2)
  invFun := fun p => (p.1, (p.2 - a p.1) / b)
  left_inv := by intro p; ext <;> simp [hb]
  right_inv := by intro p; ext <;> simp [hb, mul_div_cancel₀]
  map_add' := by intro p q; ext <;> simp; ring
  map_smul' := by intro c p; ext <;> simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Replace the second coordinate locally while preserving all other
coordinates, including family parameters and transverse chart labels. -/
theorem localAngleReparametrizationAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {angle : E × ℝ → ℝ} {x : E} {s : ℝ}
    (hAngle : ContDiffAt ℝ 2 angle (x,s))
    (hNonzero : fderiv ℝ angle (x,s) (0,1) ≠ 0) :
    ∃ label : E × ℝ → ℝ,
      label (x,angle (x,s)) = s ∧ ContDiffAt ℝ 2 label (x,angle (x,s)) ∧
      (∀ᶠ p in 𝓝 (x,angle (x,s)), angle (p.1,label p) = p.2) ∧
      (∀ᶠ p in 𝓝 (x,s), label (p.1,angle p) = p.2) ∧
      fderiv ℝ label (x,angle (x,s)) (0,1) = (fderiv ℝ angle (x,s) (0,1))⁻¹ := by
  let H : E × ℝ → E × ℝ := fun p => (p.1, angle p)
  have hH : ContDiffAt ℝ 2 H (x,s) := contDiff_fst.contDiffAt.prodMk hAngle
  let L := fderiv ℝ angle (x,s)
  let A := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let equiv := angleDerivative A (L (0,1)) hNonzero
  have hAngle' := hAngle.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hd := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.prodMk hAngle'.hasFDerivAt
  have hlin : (ContinuousLinearMap.fst ℝ E ℝ).prod L = equiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro p
    change (p.1,L p) = (p.1,L (p.1,0) + L (0,1) * p.2)
    congr 1
    have hp : p = (p.1,0) + p.2 • ((0 : E),(1 : ℝ)) := by
      ext <;> simp
    calc
      L p = L ((p.1,0) + p.2 • ((0 : E),(1 : ℝ))) := congrArg L hp
      _ = _ := by rw [map_add,map_smul,smul_eq_mul,mul_comm p.2]
  have hDeriv : HasFDerivAt H equiv.toContinuousLinearMap (x,s) := hlin ▸ hd
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hStrict := hH.hasStrictFDerivAt hDeriv hn
  let J := hH.localInverse hDeriv hn
  have hInv : J (x,angle (x,s)) = (x,s) := hH.localInverse_apply_image hDeriv hn
  have hRight : ∀ᶠ p in 𝓝 (x,angle (x,s)), H (J p) = p := hStrict.eventually_right_inverse
  have hLeft : ∀ᶠ p in 𝓝 (x,s), J (H p) = p := hStrict.eventually_left_inverse
  have hCont : ContDiffAt ℝ 2 J (x,angle (x,s)) := hH.to_localInverse hDeriv hn
  have hInDeriv : HasFDerivAt J equiv.symm.toContinuousLinearMap (x,angle (x,s)) :=
    hStrict.to_localInverse.hasFDerivAt
  refine ⟨fun p => (J p).2, congrArg Prod.snd hInv, contDiff_snd.contDiffAt.comp _ hCont, ?_, ?_, ?_⟩
  · filter_upwards [hRight] with p hp
    have hf := congrArg (fun q : E × ℝ => q.1) hp
    have hg := congrArg (fun q : E × ℝ => q.2) hp
    change (J p).1 = p.1 at hf
    change angle ((J p).1,(J p).2) = p.2 at hg
    rwa [hf] at hg
  · filter_upwards [hLeft] with p hp
    exact congrArg Prod.snd hp
  · have hd' := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp (x,angle (x,s)) hInDeriv
    change fderiv ℝ ((ContinuousLinearMap.snd ℝ E ℝ) ∘ J) (x,angle (x,s)) (0,1) = _
    rw [hd'.fderiv]
    change ((1 : ℝ) - A 0) / (L (0,1)) = (L (0,1))⁻¹
    simp [div_eq_mul_inv]

/-- A family of lines admits the same angular change while preserving its
real variation parameter. -/
theorem localAngleReparametrization {angle : ℝ × ℝ → ℝ} {s : ℝ}
    (hAngle : ContDiffAt ℝ 2 angle (0,s))
    (hNonzero : fderiv ℝ angle (0,s) (0,1) ≠ 0) :
    ∃ label : ℝ × ℝ → ℝ,
      label (0,angle (0,s)) = s ∧ ContDiffAt ℝ 2 label (0,angle (0,s)) ∧
      (∀ᶠ p in 𝓝 (0,angle (0,s)), angle (p.1,label p) = p.2) ∧
      fderiv ℝ label (0,angle (0,s)) (0,1) = (fderiv ℝ angle (0,s) (0,1))⁻¹ := by
  obtain ⟨label,h0,hC,hR,_,hd⟩ := localAngleReparametrizationAt hAngle hNonzero
  exact ⟨label,h0,hC,hR,hd⟩

/-- Local change of angular coordinate for a whole cylindrical section,
with all transverse labels included among the fixed coordinates. -/
theorem cylindricalSection_of_angleLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {R Z angle : E × ℝ → ℝ} {path : E × ℝ → Vec3 ℝ} {x : E} {s : ℝ}
    (hR : ContDiffAt ℝ 2 R (x,s)) (hZ : ContDiffAt ℝ 2 Z (x,s))
    (hAngle : ContDiffAt ℝ 2 angle (x,s)) (hNonzero : fderiv ℝ angle (x,s) (0,1) ≠ 0)
    (hPos : path =ᶠ[𝓝 (x,s)] fun p => R p • circleRadial (angle p) + Z p • basisPhi) :
    ∃ ρ ζ : E × ℝ → ℝ,
      ContDiffAt ℝ 2 ρ (x,angle (x,s)) ∧ ContDiffAt ℝ 2 ζ (x,angle (x,s)) ∧
      ρ (x,angle (x,s)) = R (x,s) ∧ ζ (x,angle (x,s)) = Z (x,s) ∧
      path =ᶠ[𝓝 (x,s)] fun p => ρ (p.1,angle p) • circleRadial (angle p) +
        ζ (p.1,angle p) • basisPhi := by
  obtain ⟨label,h0,hC,_,hLeft,_⟩ := localAngleReparametrizationAt hAngle hNonzero
  let changeAngle : E × ℝ → E × ℝ := fun p => (p.1,label p)
  have hCA : ContDiffAt ℝ 2 changeAngle (x,angle (x,s)) := contDiff_fst.contDiffAt.prodMk hC
  have hCA0 : changeAngle (x,angle (x,s)) = (x,s) := by simp [changeAngle,h0]
  have hR' : ContDiffAt ℝ 2 R (changeAngle (x,angle (x,s))) := hCA0.symm ▸ hR
  have hZ' : ContDiffAt ℝ 2 Z (changeAngle (x,angle (x,s))) := hCA0.symm ▸ hZ
  refine ⟨R ∘ changeAngle,Z ∘ changeAngle,hR'.comp _ hCA,hZ'.comp _ hCA,
    congrArg R hCA0,congrArg Z hCA0,?_⟩
  filter_upwards [hPos,hLeft] with p hp hL
  change path p = R (p.1,label (p.1,angle p)) • circleRadial (angle p) +
    Z (p.1,label (p.1,angle p)) • basisPhi
  rwa [hL,Prod.mk.eta]

/-- A line tangent to a given field stays tangent when its local toroidal
coordinate is replaced by a geometric cylindrical angle. The family
parameter is unchanged, and the meridional coordinates retain `C²`. -/
theorem cylindricalLine_of_angleLift {R Z angle : ℝ × ℝ → ℝ}
    {path : ℝ × ℝ → Vec3 ℝ} {B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : ℝ}
    (hR : ContDiffAt ℝ 2 R (0,s)) (hZ : ContDiffAt ℝ 2 Z (0,s))
    (hAngle : ContDiffAt ℝ 2 angle (0,s))
    (hNonzero : fderiv ℝ angle (0,s) (0,1) ≠ 0)
    (hPosition : path =ᶠ[𝓝 (0,s)] fun p => R p • circleRadial (angle p) + Z p • basisPhi)
    (hTangency : ∀ᶠ p in 𝓝 (0,s), ∃ χ : ℝ, HasDerivAt (fun t => path (p.1,t))
      (χ • B (p.1,path p)) p.2) :
    ∃ ρ ζ label : ℝ × ℝ → ℝ,
      let t := angle (0,s)
      ContDiffAt ℝ 2 ρ (0,t) ∧ ContDiffAt ℝ 2 ζ (0,t) ∧ ContDiffAt ℝ 2 label (0,t) ∧
      ρ (0,t) = R (0,s) ∧ ζ (0,t) = Z (0,s) ∧ label (0,t) = s ∧
      ((fun p => circularLinePosition ρ ζ p.1 p.2) =ᶠ[𝓝 (0,t)] fun p => path (p.1,label p)) ∧
      ∀ᶠ p in 𝓝 (0,t), ∃ χ : ℝ, HasDerivAt (circularLinePosition ρ ζ p.1)
        (χ • B (p.1,circularLinePosition ρ ζ p.1 p.2)) p.2 := by
  obtain ⟨label,hLabel0,hLabel,hAngleInv,_⟩ := localAngleReparametrization hAngle hNonzero
  let t := angle (0,s)
  let changeAngle : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,label p)
  have hCA : ContDiffAt ℝ 2 changeAngle (0,t) := contDiff_fst.contDiffAt.prodMk hLabel
  have hCA0 : changeAngle (0,t) = (0,s) := by simp [changeAngle, t, hLabel0]
  have hCATendsto : Tendsto changeAngle (𝓝 (0,t)) (𝓝 (0,s)) := by
    simpa only [hCA0] using hCA.continuousAt.tendsto
  let ρ := R ∘ changeAngle
  let ζ := Z ∘ changeAngle
  have hR' : ContDiffAt ℝ 2 R (changeAngle (0,t)) := hCA0.symm ▸ hR
  have hZ' : ContDiffAt ℝ 2 Z (changeAngle (0,t)) := hCA0.symm ▸ hZ
  have hρ : ContDiffAt ℝ 2 ρ (0,t) := hR'.comp _ hCA
  have hζ : ContDiffAt ℝ 2 ζ (0,t) := hZ'.comp _ hCA
  have hEq : (fun p : ℝ × ℝ => circularLinePosition ρ ζ p.1 p.2) =ᶠ[𝓝 (0,t)]
      fun p => path (changeAngle p) := by
    filter_upwards [hCATendsto.eventually hPosition, hAngleInv] with p hPos hA
    rw [hPos]
    change R (changeAngle p) • circleRadial p.2 + Z (changeAngle p) • basisPhi = _
    rw [show angle (changeAngle p) = p.2 from hA]
  refine ⟨ρ,ζ,label,hρ,hζ,hLabel,congrArg R hCA0,congrArg Z hCA0,hLabel0,hEq,?_⟩
  filter_upwards [hCATendsto.eventually hTangency, hEq.eventuallyEq_nhds,
    hLabel.eventually (by norm_num)] with p hTan hEqAt hLab
  obtain ⟨χ,hχ⟩ := hTan
  have hSlice : HasDerivAt (fun v : ℝ => (p.1,v)) ((0 : ℝ),(1 : ℝ)) p.2 := by
    simpa using (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hl := (hLab.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    |>.comp_hasDerivAt p.2 hSlice
  have hPath := hχ.scomp p.2 hl
  refine ⟨fderiv ℝ label p (0,1) * χ, ?_⟩
  have hEqSlice := hSlice.continuousAt.tendsto.eventually hEqAt
  have hDeriv := hPath.congr_of_eventuallyEq hEqSlice
  simpa only [smul_smul, ← hEqAt.eq_of_nhds] using hDeriv

/-- Construct the geometric angular lift directly from a `C²` Cartesian path
through a positive-radius circular reference line. -/
theorem geometricAngleLift_of_cartesian_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {path : E × ℝ → Vec3 ℝ} {x : E} {s t r z c : ℝ}
    (hPath : ContDiffAt ℝ 2 path (x,s)) (hr : 0 < r) (hc : c ≠ 0)
    (hRef : path (x,s) = r • circleRadial t + z • basisPhi)
    (hRefDeriv : HasDerivAt (fun σ => path (x,σ)) (c • circleTangent t) s) :
    ∃ R Z angle : E × ℝ → ℝ,
      ContDiffAt ℝ 2 R (x,s) ∧ ContDiffAt ℝ 2 Z (x,s) ∧ ContDiffAt ℝ 2 angle (x,s) ∧
      R (x,s) = r ∧ Z (x,s) = z ∧ angle (x,s) = t ∧
      fderiv ℝ angle (x,s) (0,1) ≠ 0 ∧
      path =ᶠ[𝓝 (x,s)] fun p => R p • circleRadial (angle p) + Z p • basisPhi := by
  let X : E × ℝ → ℝ := fun p => Real.cos t * path p 0 + Real.sin t * path p 1
  let Y : E × ℝ → ℝ := fun p => -Real.sin t * path p 0 + Real.cos t * path p 1
  let Z : E × ℝ → ℝ := fun p => path p 2
  let R := fun p => Real.sqrt (X p ^ 2 + Y p ^ 2)
  let angle := fun p => t + Real.arctan (Y p / X p)
  have hp (i : Fin 3) := contDiffAt_pi.mp hPath i
  have hX : ContDiffAt ℝ 2 X (x,s) := by dsimp [X]; fun_prop
  have hY : ContDiffAt ℝ 2 Y (x,s) := by dsimp [Y]; fun_prop
  have hX0 : X (x,s) = r := by
    simp [X,hRef,circleRadial,basisPhi,smul_eq_mul]
    linear_combination r * Real.sin_sq_add_cos_sq t
  have hY0 : Y (x,s) = 0 := by simp [Y,hRef,circleRadial,basisPhi,smul_eq_mul]; ring
  have hZ0 : Z (x,s) = z := by simp [Z,hRef,circleRadial,basisPhi,smul_eq_mul]
  have hX0n : X (x,s) ≠ 0 := hX0 ▸ hr.ne'
  have hRsq : ContDiffAt ℝ 2 (fun p => X p ^ 2 + Y p ^ 2) (x,s) := by fun_prop
  have hR : ContDiffAt ℝ 2 R (x,s) := hRsq.sqrt (by simp [hX0,hY0,hr.ne'])
  have hA : ContDiffAt ℝ 2 angle (x,s) := contDiffAt_const.add ((hY.div hX hX0n).arctan)
  have hR0 : R (x,s) = r := by simp [R,hX0,hY0,Real.sqrt_sq hr.le]
  have hA0 : angle (x,s) = t := by simp [angle,hY0]
  have hD (i : Fin 3) := hasDerivAt_pi.mp hRefDeriv i
  have hDx := ((hD 0).const_mul (Real.cos t)).add ((hD 1).const_mul (Real.sin t))
  have hDy := ((hD 0).const_mul (-Real.sin t)).add ((hD 1).const_mul (Real.cos t))
  have hddx : HasDerivAt (fun σ => X (x,σ)) 0 s := hDx.congr_deriv (by
    simp [circleTangent,smul_eq_mul]; ring)
  have hddy : HasDerivAt (fun σ => Y (x,σ)) c s := hDy.congr_deriv (by
    simp [circleTangent,smul_eq_mul]
    linear_combination c * Real.sin_sq_add_cos_sq t)
  have had := ((hddy.div hddx hX0n).arctan).const_add t
  have hAd : HasDerivAt (fun σ => angle (x,σ)) (c / r) s := had.congr_deriv (by
    simp [hX0,hY0]
    field_simp)
  have hv : HasDerivAt (fun σ : ℝ => (x,σ)) ((0 : E),(1 : ℝ)) s := by
    simpa using (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  have hAd' := (hA.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    |>.comp_hasDerivAt s hv
  have hAn : fderiv ℝ angle (x,s) (0,1) ≠ 0 := by
    rw [← hAd'.deriv]
    change deriv (fun σ => angle (x,σ)) s ≠ 0
    rw [hAd.deriv]
    exact div_ne_zero hc hr.ne'
  refine ⟨R,Z,angle,hR,hp 2,hA,hR0,hZ0,hA0,hAn,?_⟩
  have hXp : ∀ᶠ p in 𝓝 (x,s), 0 < X p :=
    hX.continuousAt.eventually (Ioi_mem_nhds (hX0.symm ▸ hr))
  filter_upwards [hXp] with p hp'
  exact (cartesian_eq_angularFrame (q := path p) (t := t) hp').symm

/-- Construct a whole local cylindrical section directly from the
Cartesian chart and its nonzero toroidal tangent at the reference. -/
theorem cylindricalSection_of_cartesian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {path : E × ℝ → Vec3 ℝ} {x : E} {s t r z c : ℝ}
    (hPath : ContDiffAt ℝ 2 path (x,s)) (hr : 0 < r) (hc : c ≠ 0)
    (hRef : path (x,s) = r • circleRadial t + z • basisPhi)
    (hRefDeriv : HasDerivAt (fun σ => path (x,σ)) (c • circleTangent t) s) :
    ∃ ρ ζ angle : E × ℝ → ℝ,
      ContDiffAt ℝ 2 ρ (x,t) ∧ ContDiffAt ℝ 2 ζ (x,t) ∧ ContDiffAt ℝ 2 angle (x,s) ∧
      ρ (x,t) = r ∧ ζ (x,t) = z ∧ angle (x,s) = t ∧
      fderiv ℝ angle (x,s) (0,1) ≠ 0 ∧
      path =ᶠ[𝓝 (x,s)] fun p => ρ (p.1,angle p) • circleRadial (angle p) +
        ζ (p.1,angle p) • basisPhi := by
  obtain ⟨R,Z,angle,hR,hZ,hA,hR0,hZ0,hA0,hAn,hP⟩ :=
    geometricAngleLift_of_cartesian_path hPath hr hc hRef hRefDeriv
  obtain ⟨ρ,ζ,hρ,hζ,hρ0,hζ0,hEq⟩ := cylindricalSection_of_angleLift hR hZ hA hAn hP
  simp only [hA0,hR0,hZ0] at hρ hζ hρ0 hζ0
  exact ⟨ρ,ζ,angle,hρ,hζ,hA,hρ0,hζ0,hA0,hAn,hEq⟩

/-- A Cartesian magnetic line through a positive-radius reference circle has
local geometric-angle meridional coordinates. The hypotheses are formulated
for the original line and require no angular lift or cylindrical derivatives. -/
theorem cylindricalLine_of_cartesian_tangency {path : ℝ × ℝ → Vec3 ℝ}
    {B : ℝ × Vec3 ℝ → Vec3 ℝ} {s t r z c : ℝ}
    (hPath : ContDiffAt ℝ 2 path (0,s)) (hr : 0 < r) (hc : c ≠ 0)
    (hRef : path (0,s) = r • circleRadial t + z • basisPhi)
    (hRefDeriv : HasDerivAt (fun σ => path (0,σ)) (c • circleTangent t) s)
    (hTangency : ∀ᶠ p in 𝓝 (0,s), ∃ χ : ℝ, HasDerivAt (fun σ => path (p.1,σ))
      (χ • B (p.1,path p)) p.2) :
    ∃ ρ ζ label : ℝ × ℝ → ℝ,
      ContDiffAt ℝ 2 ρ (0,t) ∧ ContDiffAt ℝ 2 ζ (0,t) ∧ ContDiffAt ℝ 2 label (0,t) ∧
      ρ (0,t) = r ∧ ζ (0,t) = z ∧ label (0,t) = s ∧
      ((fun p => circularLinePosition ρ ζ p.1 p.2) =ᶠ[𝓝 (0,t)] fun p => path (p.1,label p)) ∧
      ∀ᶠ p in 𝓝 (0,t), ∃ χ : ℝ, HasDerivAt (circularLinePosition ρ ζ p.1)
        (χ • B (p.1,circularLinePosition ρ ζ p.1 p.2)) p.2 := by
  obtain ⟨R,Z,angle,hR,hZ,hA,hR0,hZ0,hA0,hAn,hP⟩ :=
    geometricAngleLift_of_cartesian_path hPath hr hc hRef hRefDeriv
  obtain ⟨ρ,ζ,label,hρ,hζ,hLabel,hρ0,hζ0,hLabel0,hEq,hTan⟩ :=
    cylindricalLine_of_angleLift hR hZ hA hAn hP hTangency
  simp only [hA0,hR0,hZ0] at hρ hζ hLabel hρ0 hζ0 hLabel0 hEq hTan
  exact ⟨ρ,ζ,label,hρ,hζ,hLabel,hρ0,hζ0,hLabel0,hEq,hTan⟩

end GarrenBoozer.Vacuum
