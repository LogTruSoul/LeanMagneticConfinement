import GarrenBoozer.Vacuum.DerivedModalJet
import GarrenBoozer.Geometry.DiskPullback
import GarrenBoozer.Geometry.CircularAxis
import GarrenBoozer.NearAxis.WeakTaylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Local periodic angular reduction of a cylindrical magnetic covector. -/

namespace GarrenBoozer.Vacuum

open Geometry NearAxis AddCircle MeasureTheory Filter Matrix
open scoped Topology

noncomputable section

/-- A genuine periodic angular derivative satisfies the weak derivative
identity. Integration by parts is carried out on one real lift of the circle. -/
theorem weakToroidalDerivative_of_hasDerivAt {T : ℝ} [Fact (0 < T)]
    (f g : C(AddCircle T, ℂ))
    (h : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f (t : AddCircle T)) (g (s : AddCircle T)) s) :
    WeakToroidalDerivative f g := by
  intro η η' hη hη'
  let u := fun s : ℝ => η (s : AddCircle T)
  let du := fun s : ℝ => η' (s : AddCircle T)
  let v := fun s : ℝ => f (s : AddCircle T)
  let dv := fun s : ℝ => g (s : AddCircle T)
  have hdu : Continuous du := by
    have he : deriv u = du := funext (fun s => (hη' s).deriv)
    rw [← he]
    exact (hη 1).continuous_deriv_one
  have hv : Continuous v := f.continuous.comp (AddCircle.continuous_mk' _)
  have hdv : Continuous dv := g.continuous.comp (AddCircle.continuous_mk' _)
  have hu : Continuous u := (hη 1).continuous
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := T) hu.continuousOn hv.continuousOn (fun s _ => hη' s)
    (fun s _ => h s) (hdu.intervalIntegrable _ _) (hdv.intervalIntegrable _ _)
  have he0 : (T : AddCircle T) = ((0 : ℝ) : AddCircle T) := by
    simpa only [zero_add] using AddCircle.coe_add_period T 0
  have hu' : u T = u 0 := congrArg η he0
  have hv' : v T = v 0 := congrArg (f : AddCircle T → ℂ) he0
  rw [hu', hv', sub_self, zero_sub] at hI
  simp only [AddCircle.integral_haarAddCircle]
  rw [← AddCircle.intervalIntegral_preimage T 0, ← AddCircle.intervalIntegral_preimage T 0]
  simp only [zero_add]
  change T⁻¹ • (∫ s in 0..T, u s * dv s) = -(T⁻¹ • ∫ s in 0..T, du s * v s)
  rw [hI, smul_neg]

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

abbrev ToroidalTrace := C(AddCircle (2 * Real.pi), ℂ)

/-- A directional derivative in the meridional variables, valued in the
space of continuous angular traces with its uniform norm. -/
def tracePartial (A : Transverse → ToroidalTrace) (i : Fin 2) (w : Transverse) : ToroidalTrace :=
  fderiv ℝ A w (transverseBasis i)

/-- The actual normalized Fourier coefficient of a periodic angular trace. -/
def traceMode (m : ℤ) (A : Transverse → ToroidalTrace) (w : Transverse) : ℂ :=
  fourierCoefficientCLM m (A w)

theorem meridionalPartial_traceMode (m : ℤ) {A : Transverse → ToroidalTrace} {w : Transverse}
    (hA : DifferentiableAt ℝ A w) (i : Fin 2) :
    meridionalPartial (traceMode m A) i w = traceMode m (tracePartial A i) w := by
  let L := (fourierCoefficientCLM m : ToroidalTrace →L[ℂ] ℂ).restrictScalars ℝ
  change fderiv ℝ (L ∘ A) w (transverseBasis i) = _
  rw [L.fderiv_comp_left hA]
  rfl

theorem traceMode_smooth {n : WithTop ℕ∞} (m : ℤ)
    {A : Transverse → ToroidalTrace} {w : Transverse}
    (hA : ContDiffAt ℝ n A w) : ContDiffAt ℝ n (traceMode m A) w :=
  ((fourierCoefficientCLM m : ToroidalTrace →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffAt.comp w hA

theorem angularMultiplier (m : ℤ) :
    (2 * Real.pi * Complex.I * m / ((2 * Real.pi : ℝ) : ℂ)) = (m : ℂ) * Complex.I := by
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Weak angular differentiation and genuine meridional differentiation
give the two modal closure equations without any formal series. -/
theorem mode_closedness_of_periodicPartial (m : ℤ) (A : Fin 3 → Transverse → ToroidalTrace)
    (w : Transverse) (hA : DifferentiableAt ℝ (A 2) w) (i : Fin 2)
    (h : WeakToroidalDerivative (A i.castSucc w) (tracePartial (A 2) i w)) :
    meridionalPartial (traceMode m (A 2)) i w =
      ((m : ℂ)*Complex.I) * traceMode m (A i.castSucc) w := by
  rw [meridionalPartial_traceMode m hA i]
  unfold traceMode
  rw [fourierCoefficientCLM_apply, fourierCoefficientCLM_apply,
    fourierCoeff_weakToroidalDerivative h m, angularMultiplier]

/-- Cylindrical coordinates with ξ = R − 1, ordered ξ, Z and φ, in a real
angular lift. This is the map into physical Euclidean space. -/
def centeredCylindricalChart (a : Vec3 ℝ) : Vec3 ℝ :=
  ![(1+a 0)*Real.cos (a 2), (1+a 0)*Real.sin (a 2), a 1]

private theorem centeredCylindricalChart_smooth : ContDiff ℝ 2 centeredCylindricalChart := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun a : Vec3 ℝ => a i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact (contDiff_const.add (h 0)).mul (h 2).cos
  · exact (contDiff_const.add (h 0)).mul (h 2).sin
  · exact h 1

/-- The covariant cylindrical components of a physical Euclidean field. -/
def cylindricalCovectorComponent (B : Vec3 ℝ → Vec3 ℝ) (i : Fin 3) (a : Vec3 ℝ) : ℝ :=
  pullbackDual B centeredCylindricalChart a (Pi.single i 1)

theorem cylindricalCovectorComponent_diff {B : Vec3 ℝ → Vec3 ℝ} {a : Vec3 ℝ}
    (hB : DifferentiableAt ℝ B (centeredCylindricalChart a)) (i : Fin 3) :
    DifferentiableAt ℝ (cylindricalCovectorComponent B i) a := by
  have hC : ContDiffAt ℝ 2 centeredCylindricalChart a := centeredCylindricalChart_smooth.contDiffAt
  have hFrame : DifferentiableAt ℝ (fun v => fderiv ℝ centeredCylindricalChart v (Pi.single i 1)) a :=
    ((hC.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const _)
  have hComp : DifferentiableAt ℝ (B ∘ centeredCylindricalChart) a :=
    hB.comp a (hC.differentiableAt (by norm_num))
  have hterm (j : Fin 3) :
      DifferentiableAt ℝ (fun v => B (centeredCylindricalChart v) j *
        fderiv ℝ centeredCylindricalChart v (Pi.single i 1) j) a := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
    exact (L.differentiableAt.comp a hComp).mul (L.differentiableAt.comp a hFrame)
  unfold cylindricalCovectorComponent pullbackDual dotProduct
  simp only [Fin.sum_univ_three]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

private theorem cylindricalCovector_closed_row {B : Vec3 ℝ → Vec3 ℝ} {a : Vec3 ℝ}
    (hB : DifferentiableAt ℝ B (centeredCylindricalChart a))
    (hcurl : curl B (centeredCylindricalChart a) = 0) (i : Fin 2) :
    fderiv ℝ (cylindricalCovectorComponent B 2) a (Pi.single i.castSucc 1) =
      fderiv ℝ (cylindricalCovectorComponent B i.castSucc) a basisPhi := by
  have he : (Pi.single (2 : Fin 3) (1 : ℝ)) = basisPhi := by
    ext k
    fin_cases k <;> simp [basisPhi]
  have ha : alternatingDerivative (pullbackDual B centeredCylindricalChart) a
      (Pi.single i.castSucc 1) basisPhi = 0 := by
    rw [alternatingDerivative_pullbackDual hB centeredCylindricalChart_smooth.contDiffAt,
      exteriorOf_eq_curl_cross]
    change (curl B (centeredCylindricalChart a) ⨯₃ _ : Vec3 ℝ) ⬝ᵥ _ = 0
    rw [hcurl]
    simp
  unfold cylindricalCovectorComponent
  rw [he]
  exact sub_eq_zero.mp ha

private theorem tracePartial_eval {A : Transverse → ToroidalTrace} {w : Transverse}
    (hA : DifferentiableAt ℝ A w) (i : Fin 2) (t : AddCircle (2*Real.pi)) :
    tracePartial A i w t =
      fderiv ℝ (fun v => A v t) w (transverseBasis i) := by
  let L : ToroidalTrace →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ t
  change L (fderiv ℝ A w (transverseBasis i)) = fderiv ℝ (L ∘ A) w (transverseBasis i)
  rw [L.fderiv_comp_left hA]
  rfl

private theorem slice_differentiableAt (t : ℝ) (w : Transverse) :
    DifferentiableAt ℝ (transverseSlice t) w :=
  (transverseInclusion.hasFDerivAt.add_const (t • basisPhi)).differentiableAt

private theorem slice_angularDerivative (t : ℝ) (w : Transverse) :
    HasDerivAt (fun s : ℝ => transverseSlice s w) basisPhi t := by
  simpa only [transverseSlice, id_eq, one_smul] using
    ((hasDerivAt_id t).smul_const (basisPhi : Vec3 ℝ)).const_add (transverseInclusion w)

/-- Curl-free physical data give the weak toroidal derivative identities
for the actual periodic cylindrical covector. The meridional derivative
of its φ component is taken in the uniform angular-trace norm. -/
theorem weak_closedness_of_physical_curl {B : Vec3 ℝ → Vec3 ℝ} (w : Transverse)
    (A : Fin 3 → Transverse → ToroidalTrace) (hA : DifferentiableAt ℝ (A 2) w)
    (hLift : ∀ᶠ v in 𝓝 w, ∀ (j : Fin 3) (s : ℝ),
      A j v (s : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent B j (transverseSlice s v) : ℂ))
    (hB : ∀ s : ℝ, DifferentiableAt ℝ B (centeredCylindricalChart (transverseSlice s w)))
    (hcurl : ∀ s : ℝ, curl B (centeredCylindricalChart (transverseSlice s w)) = 0)
    (i : Fin 2) :
    WeakToroidalDerivative (A i.castSucc w) (tracePartial (A 2) i w) := by
  apply weakToroidalDerivative_of_hasDerivAt
  intro t
  let a := transverseSlice t w
  let Q := cylindricalCovectorComponent B 2
  let E := cylindricalCovectorComponent B i.castSucc
  have hQ : DifferentiableAt ℝ Q a := cylindricalCovectorComponent_diff (hB t) 2
  have hE : DifferentiableAt ℝ E a := cylindricalCovectorComponent_diff (hB t) i.castSucc
  have hQw : DifferentiableAt ℝ (Q ∘ transverseSlice t) w :=
    hQ.comp w (slice_differentiableAt t w)
  have hLe : (fun v => A 2 v (t : AddCircle (2*Real.pi))) =ᶠ[𝓝 w]
      Complex.ofRealCLM ∘ Q ∘ transverseSlice t := hLift.mono (fun v hv => hv 2 t)
  have hDeriv : tracePartial (A 2) i w (t : AddCircle (2*Real.pi)) =
      (fderiv ℝ E a basisPhi : ℂ) := by
    rw [tracePartial_eval hA, hLe.fderiv_eq, Complex.ofRealCLM.fderiv_comp_left hQw]
    change (transversePartial (Q ∘ transverseSlice t) i w : ℂ) = _
    rw [transversePartial_slice hQ i, cylindricalCovector_closed_row (hB t) (hcurl t)]
  have hAngle := (Complex.ofRealCLM.hasFDerivAt.comp a hE.hasFDerivAt).comp_hasDerivAt t
    (slice_angularDerivative t w)
  have he : (fun s : ℝ => A i.castSucc w (s : AddCircle (2*Real.pi))) =
      (Complex.ofRealCLM ∘ E) ∘ (fun s : ℝ => transverseSlice s w) :=
    funext (fun s => hLift.self_of_nhds i.castSucc s)
  rw [he, hDeriv]
  exact hAngle

/-- Fourier projection of the two physical curl equations at a point
of the meridional disk. The resulting scalar multiplier is exactly im. -/
theorem modal_closedness_of_physical_curl (m : ℤ) {B : Vec3 ℝ → Vec3 ℝ} (w : Transverse)
    (A : Fin 3 → Transverse → ToroidalTrace) (hA : DifferentiableAt ℝ (A 2) w)
    (hLift : ∀ᶠ v in 𝓝 w, ∀ (j : Fin 3) (s : ℝ),
      A j v (s : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent B j (transverseSlice s v) : ℂ))
    (hB : ∀ s : ℝ, DifferentiableAt ℝ B (centeredCylindricalChart (transverseSlice s w)))
    (hcurl : ∀ s : ℝ, curl B (centeredCylindricalChart (transverseSlice s w)) = 0)
    (i : Fin 2) :
    meridionalPartial (traceMode m (A 2)) i w =
      ((m : ℂ)*Complex.I) * traceMode m (A i.castSucc) w :=
  mode_closedness_of_periodicPartial m A w hA i
    (weak_closedness_of_physical_curl w A hA hLift hB hcurl i)

private def vecProj (i : Fin 3) : Vec3 ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

private theorem fderiv_centeredCylindricalChart (a v : Vec3 ℝ) :
    fderiv ℝ centeredCylindricalChart a v = v 0 • circleRadial (a 2) +
      v 1 • basisPhi + ((1+a 0)*v 2) • circleTangent (a 2) := by
  have hr := (hasDerivAt_circleRadial (a 2)).hasFDerivAt.comp a ((vecProj 2).hasFDerivAt)
  have h := ((((vecProj 0).hasFDerivAt).const_add 1).smul hr).add
    ((vecProj 1).hasFDerivAt.smul_const (basisPhi : Vec3 ℝ))
  have he : centeredCylindricalChart =
      fun p => (1 + p 0) • circleRadial (p 2) + p 1 • basisPhi := by
    funext p j
    fin_cases j <;> simp [centeredCylindricalChart, circleRadial, basisPhi]
  rw [he]
  erw [h.fderiv]
  change (1+a 0) • (v 2 • circleTangent (a 2)) + v 0 • circleRadial (a 2) + v 1 • basisPhi = _
  rw [smul_smul]
  abel

private theorem fderiv_dot {F G : Vec3 ℝ → Vec3 ℝ} {a : Vec3 ℝ}
    (hF : DifferentiableAt ℝ F a) (hG : DifferentiableAt ℝ G a) (v : Vec3 ℝ) :
    fderiv ℝ (fun w => F w ⬝ᵥ G w) a v =
      fderiv ℝ F a v ⬝ᵥ G a + F a ⬝ᵥ fderiv ℝ G a v := by
  have dF (i : Fin 3) := (vecProj i).hasFDerivAt.comp a hF.hasFDerivAt
  have dG (i : Fin 3) := (vecProj i).hasFDerivAt.comp a hG.hasFDerivAt
  have h (i : Fin 3) := (dF i).mul (dG i)
  have hd := (((h 0).add (h 1)).add (h 2)).fderiv
  simp only [dotProduct, Fin.sum_univ_three]
  erw [hd]
  simp [vecProj]
  ring

private theorem circleRadial_partial (a v : Vec3 ℝ) :
    fderiv ℝ (fun w : Vec3 ℝ => circleRadial (w 2)) a v = v 2 • circleTangent (a 2) := by
  have h := ((hasDerivAt_circleRadial (a 2)).hasFDerivAt.comp a (vecProj 2).hasFDerivAt).fderiv
  erw [h]
  rfl

private theorem circleTangentFrame_partial (a v : Vec3 ℝ) :
    fderiv ℝ (fun w : Vec3 ℝ => (1+w 0) • circleTangent (w 2)) a v =
      v 0 • circleTangent (a 2) - ((1+a 0)*v 2) • circleRadial (a 2) := by
  have ht := (hasDerivAt_circleTangent (a 2)).hasFDerivAt.comp a (vecProj 2).hasFDerivAt
  have h := ((((vecProj 0).hasFDerivAt).const_add 1).smul ht).fderiv
  erw [h]
  change (1+a 0) • (v 2 • -circleRadial (a 2)) + v 0 • circleTangent (a 2) = _
  simp [smul_smul, sub_eq_add_neg, add_comm]

private theorem cylindricalCovector_R {B : Vec3 ℝ → Vec3 ℝ} :
    cylindricalCovectorComponent B 0 =
      fun a => (B ∘ centeredCylindricalChart) a ⬝ᵥ circleRadial (a 2) := by
  funext a
  unfold cylindricalCovectorComponent pullbackDual
  rw [fderiv_centeredCylindricalChart]
  simp

private theorem cylindricalCovector_Z {B : Vec3 ℝ → Vec3 ℝ} :
    cylindricalCovectorComponent B 1 =
      fun a => (B ∘ centeredCylindricalChart) a ⬝ᵥ basisPhi := by
  funext a
  unfold cylindricalCovectorComponent pullbackDual
  rw [fderiv_centeredCylindricalChart]
  simp

private theorem cylindricalCovector_Phi {B : Vec3 ℝ → Vec3 ℝ} :
    cylindricalCovectorComponent B 2 =
      fun a => (B ∘ centeredCylindricalChart) a ⬝ᵥ ((1+a 0) • circleTangent (a 2)) := by
  funext a
  unfold cylindricalCovectorComponent pullbackDual
  rw [fderiv_centeredCylindricalChart]
  simp

/-- Meridional covector components are also physical orthonormal components. -/
theorem cylindricalCovector_meridional (B : Vec3 ℝ → Vec3 ℝ) (a : Vec3 ℝ) :
    cylindricalCovectorComponent B 0 a =
      B (centeredCylindricalChart a) ⬝ᵥ circleRadial (a 2) ∧
    cylindricalCovectorComponent B 1 a =
      B (centeredCylindricalChart a) ⬝ᵥ basisPhi :=
  ⟨congrFun cylindricalCovector_R a, congrFun cylindricalCovector_Z a⟩

/-- The angular covector component is the orthonormal toroidal component
multiplied by the physical radius. -/
theorem cylindricalCovector_azimuthal (B : Vec3 ℝ → Vec3 ℝ) (a : Vec3 ℝ) :
    cylindricalCovectorComponent B 2 a =
      (1+a 0) * (B (centeredCylindricalChart a) ⬝ᵥ circleTangent (a 2)) := by
  rw [cylindricalCovector_Phi]
  simp [dotProduct_smul]

private theorem trace_rotatingFrame (L : Vec3 ℝ →L[ℝ] Vec3 ℝ) (t : ℝ) :
    L (circleRadial t) ⬝ᵥ circleRadial t + L basisPhi ⬝ᵥ basisPhi +
      L (circleTangent t) ⬝ᵥ circleTangent t = L basisU 0 + L basisV 1 + L basisPhi 2 := by
  have hr : circleRadial t = Real.cos t • basisU + Real.sin t • basisV := by
    ext j
    fin_cases j <;> simp [circleRadial, basisU, basisV]
  have ht : circleTangent t = -Real.sin t • basisU + Real.cos t • basisV := by
    ext j
    fin_cases j <;> simp [circleTangent, basisU, basisV]
  rw [hr, ht]
  simp only [map_add, map_smul, dotProduct, Fin.sum_univ_three, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  simp [basisU, basisV, basisPhi, add_mul]
  linear_combination
    (L ![1,0,0] 0 + L ![0,1,0] 1) * Real.sin_sq_add_cos_sq t

/-- Physical divergence in actual cylindrical covector components. The
azimuthal component is covariant, so it appears divided by R². -/
theorem cylindricalCovector_divergence {B : Vec3 ℝ → Vec3 ℝ} {a : Vec3 ℝ}
    (hB : DifferentiableAt ℝ B (centeredCylindricalChart a)) (hR : 1 + a 0 ≠ 0) :
    fderiv ℝ (cylindricalCovectorComponent B 0) a (Pi.single 0 1) +
      cylindricalCovectorComponent B 0 a / (1+a 0) +
      fderiv ℝ (cylindricalCovectorComponent B 1) a (Pi.single 1 1) +
      fderiv ℝ (cylindricalCovectorComponent B 2) a basisPhi / (1+a 0)^2 =
        divergence B (centeredCylindricalChart a) := by
  let L := fderiv ℝ B (centeredCylindricalChart a)
  let r := 1 + a 0
  have hC := centeredCylindricalChart_smooth.contDiffAt.differentiableAt
    (x := a) (by norm_num)
  have hComp : DifferentiableAt ℝ (B ∘ centeredCylindricalChart) a := hB.comp a hC
  have hComp' (v : Vec3 ℝ) :
      fderiv ℝ (B ∘ centeredCylindricalChart) a v =
        L (fderiv ℝ centeredCylindricalChart a v) := by
    rw [fderiv_comp a hB hC]
    rfl
  have hr : DifferentiableAt ℝ (fun w : Vec3 ℝ => circleRadial (w 2)) a := by
    change DifferentiableAt ℝ (circleRadial ∘ (vecProj 2)) a
    exact ((hasDerivAt_circleRadial (vecProj 2 a)).hasFDerivAt.comp a
      (vecProj 2).hasFDerivAt).differentiableAt
  have ht : DifferentiableAt ℝ (fun w : Vec3 ℝ => (1+w 0) • circleTangent (w 2)) a :=
    ((((vecProj 0).hasFDerivAt).const_add 1).smul
      ((hasDerivAt_circleTangent (a 2)).hasFDerivAt.comp a (vecProj 2).hasFDerivAt)).differentiableAt
  have hval₀ : fderiv ℝ (cylindricalCovectorComponent B 0) a (Pi.single 0 1) =
      L (circleRadial (a 2)) ⬝ᵥ circleRadial (a 2) := by
    rw [cylindricalCovector_R, fderiv_dot hComp hr, hComp', circleRadial_partial,
      fderiv_centeredCylindricalChart]
    simp
  have hval₁ : fderiv ℝ (cylindricalCovectorComponent B 1) a (Pi.single 1 1) =
      L basisPhi ⬝ᵥ basisPhi := by
    rw [cylindricalCovector_Z, fderiv_dot hComp (differentiableAt_const _), hComp',
      fderiv_centeredCylindricalChart]
    simp
  have hval₂ : fderiv ℝ (cylindricalCovectorComponent B 2) a basisPhi =
      r^2 * (L (circleTangent (a 2)) ⬝ᵥ circleTangent (a 2)) -
        r * cylindricalCovectorComponent B 0 a := by
    rw [cylindricalCovector_Phi, fderiv_dot hComp ht, hComp', circleTangentFrame_partial,
      fderiv_centeredCylindricalChart, cylindricalCovector_R]
    simp [basisPhi, L, r, smul_dotProduct, dotProduct_smul, pow_two, mul_assoc, sub_eq_add_neg]
  change _ + _ / r + _ + _ / r^2 = _
  rw [hval₀, hval₁, hval₂]
  have htrace := trace_rotatingFrame L (a 2)
  change _ = L basisU 0 + L basisV 1 + L basisPhi 2
  rw [← htrace]
  field_simp [show r ≠ 0 from hR]
  ring

private theorem tracePartial_eval_physical {B : Vec3 ℝ → Vec3 ℝ} (w : Transverse)
    (A : Fin 3 → Transverse → ToroidalTrace) (j : Fin 3)
    (hA : DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ v in 𝓝 w, ∀ (k : Fin 3) (s : ℝ),
      A k v (s : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent B k (transverseSlice s v) : ℂ))
    (t : ℝ) (hB : DifferentiableAt ℝ B (centeredCylindricalChart (transverseSlice t w)))
    (i : Fin 2) : tracePartial (A j) i w (t : AddCircle (2*Real.pi)) =
      (fderiv ℝ (cylindricalCovectorComponent B j) (transverseSlice t w) (Pi.single i.castSucc 1) : ℂ) := by
  let Q := cylindricalCovectorComponent B j
  have hQ : DifferentiableAt ℝ Q (transverseSlice t w) := cylindricalCovectorComponent_diff hB j
  have hQw : DifferentiableAt ℝ (Q ∘ transverseSlice t) w :=
    hQ.comp w (slice_differentiableAt t w)
  have he : (fun v => A j v (t : AddCircle (2*Real.pi))) =ᶠ[𝓝 w]
      Complex.ofRealCLM ∘ Q ∘ transverseSlice t := hLift.mono (fun _ h => h j t)
  rw [tracePartial_eval hA, he.fderiv_eq, Complex.ofRealCLM.fderiv_comp_left hQw]
  change (transversePartial (Q ∘ transverseSlice t) i w : ℂ) = _
  rw [transversePartial_slice hQ i]

private theorem hasDerivAt_angularTrace {B : Vec3 ℝ → Vec3 ℝ} (w : Transverse)
    (A : Fin 3 → Transverse → ToroidalTrace) (j : Fin 3)
    (hLift : ∀ s : ℝ, A j w (s : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent B j (transverseSlice s w) : ℂ))
    (t : ℝ) (hB : DifferentiableAt ℝ B (centeredCylindricalChart (transverseSlice t w))) :
    HasDerivAt (fun s : ℝ => A j w (s : AddCircle (2*Real.pi)))
      (fderiv ℝ (cylindricalCovectorComponent B j) (transverseSlice t w) basisPhi : ℂ) t := by
  let Q := cylindricalCovectorComponent B j
  have hQ : DifferentiableAt ℝ Q (transverseSlice t w) := cylindricalCovectorComponent_diff hB j
  have hAngle := (Complex.ofRealCLM.hasFDerivAt.comp (transverseSlice t w) hQ.hasFDerivAt).comp_hasDerivAt t
    (slice_angularDerivative t w)
  have he : (fun s : ℝ => A j w (s : AddCircle (2*Real.pi))) =
      (Complex.ofRealCLM ∘ Q) ∘ (fun s : ℝ => transverseSlice s w) := funext hLift
  rw [he]
  exact hAngle

/-- The physical solenoidal equation on a cylindrical slice is the modal
covector divergence equation after Fourier testing. The Fourier test only
requires the weak toroidal derivative. -/
theorem mode_divergence_of_physical_divergence (m : ℤ) {B : Vec3 ℝ → Vec3 ℝ} (w : Transverse)
    (A : Fin 3 → Transverse → ToroidalTrace) (hA : ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ v in 𝓝 w, ∀ (j : Fin 3) (s : ℝ),
      A j v (s : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent B j (transverseSlice s v) : ℂ))
    (hB : ∀ s : ℝ, DifferentiableAt ℝ B (centeredCylindricalChart (transverseSlice s w)))
    (hdiv : ∀ s : ℝ, divergence B (centeredCylindricalChart (transverseSlice s w)) = 0)
    (hRadius : meridionalRadius w ≠ 0) :
    modalCovectorDivergence ((m : ℂ)*Complex.I)
      (traceMode m (A 0)) (traceMode m (A 1)) (traceMode m (A 2)) w = 0 := by
  let R := meridionalRadius w
  let g : ToroidalTrace := -(R^2 • (tracePartial (A 0) 0 w + R⁻¹ • A 0 w + tracePartial (A 1) 1 w))
  have hDeriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => A 2 w (s : AddCircle (2*Real.pi)))
      (g (t : AddCircle (2*Real.pi))) t := by
    intro t
    let a := transverseSlice t w
    have hRa : 1 + a 0 = R := by
      dsimp [a, R, meridionalRadius]
      rw [transverseSlice_coordinates]
      rfl
    have he := cylindricalCovector_divergence (hB t) (by rwa [hRa])
    rw [hRa, hdiv t] at he
    have hphi : fderiv ℝ (cylindricalCovectorComponent B 2) a basisPhi =
        -(R^2 * (fderiv ℝ (cylindricalCovectorComponent B 0) a (Pi.single 0 1) +
          R⁻¹ * cylindricalCovectorComponent B 0 a +
          fderiv ℝ (cylindricalCovectorComponent B 1) a (Pi.single 1 1))) := by
      calc
        _ = -(fderiv ℝ (cylindricalCovectorComponent B 0) a (Pi.single 0 1) +
            cylindricalCovectorComponent B 0 a / R +
            fderiv ℝ (cylindricalCovectorComponent B 1) a (Pi.single 1 1)) * R^2 :=
          (div_eq_iff (pow_ne_zero 2 hRadius)).1 (by linear_combination he)
        _ = _ := by rw [div_eq_inv_mul]; ring
    have hg : g (t : AddCircle (2*Real.pi)) =
        (fderiv ℝ (cylindricalCovectorComponent B 2) a basisPhi : ℂ) := by
      have hr := tracePartial_eval_physical w A 0 (hA 0) hLift t (hB t) 0
      have hz := tracePartial_eval_physical w A 1 (hA 1) hLift t (hB t) 1
      simp only [g, ContinuousMap.neg_apply, ContinuousMap.smul_apply,
        ContinuousMap.add_apply, Complex.real_smul, hLift.self_of_nhds 0 t, hr, hz]
      exact_mod_cast hphi.symm
    rw [hg]
    exact hasDerivAt_angularTrace w A 2 (hLift.self_of_nhds 2) t (hB t)
  have hf := fourierCoeff_weakToroidalDerivative
    (weakToroidalDerivative_of_hasDerivAt (A 2 w) g hDeriv) m
  rw [angularMultiplier] at hf
  let L := (fourierCoefficientCLM m : ToroidalTrace →L[ℂ] ℂ).restrictScalars ℝ
  change L g = ((m : ℂ)*Complex.I) * traceMode m (A 2) w at hf
  have hf' : ((m : ℂ)*Complex.I) * traceMode m (A 2) w =
      -((R : ℂ)^2 * (traceMode m (tracePartial (A 0) 0) w +
        (R : ℂ)⁻¹ * traceMode m (A 0) w +
        traceMode m (tracePartial (A 1) 1) w)) := by
    rw [← hf]
    simp only [g, map_neg, map_smul, map_add, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
    rfl
  unfold modalCovectorDivergence
  rw [meridionalPartial_traceMode m (hA 0), meridionalPartial_traceMode m (hA 1), hf']
  change _ + _ / (R : ℂ) + _ + _ / (R : ℂ)^2 = 0
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRadius
  field_simp [hRc]
  ring

/-- A nonzero mode of an actual vacuum field on the centered cylindrical
tube has a scalar potential on the meridional disk. The derivative and
regularity hypotheses concern its continuous angular traces. -/
theorem modalPotential_of_periodic_vacuum_of_modalRegular (m : ℤ) (hm : m ≠ 0) {B : Vec3 ℝ → Vec3 ℝ}
    (A : Fin 3 → Transverse → ToroidalTrace) (hMode4 : ContDiffAt ℝ 4 (traceMode m (A 2)) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ v : Transverse in 𝓝 0, ∀ (j : Fin 3) (s : ℝ),
      A j v (s : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent B j (transverseSlice s v) : ℂ))
    (hVac : ∀ᶠ w : Transverse in 𝓝 0, ∀ s : ℝ,
      DifferentiableAt ℝ B (centeredCylindricalChart (transverseSlice s w)) ∧
        curl B (centeredCylindricalChart (transverseSlice s w)) = 0 ∧
        divergence B (centeredCylindricalChart (transverseSlice s w)) = 0) :
    let d := (m : ℂ)*Complex.I
    let V := fun w => traceMode m (A 2) w / d
    ContDiffAt ℝ 4 V 0 ∧ meridionalPartial V 0 =ᶠ[𝓝 0] traceMode m (A 0) ∧
      meridionalPartial V 1 =ᶠ[𝓝 0] traceMode m (A 1) ∧
      complexModalEquation ((m : ℝ)^2) V =ᶠ[𝓝 0] 0 := by
  let d := (m : ℂ)*Complex.I
  let x := (m : ℝ)^2
  have hd : d ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
  have hf : d^2 = -(x : ℂ) := by
    dsimp [d,x]
    rw [mul_pow, Complex.I_sq, Complex.ofReal_pow]
    push_cast
    ring
  have hL : ∀ᶠ v : Transverse in 𝓝 0, ∀ᶠ w in 𝓝 v, ∀ (j : Fin 3) (s : ℝ),
      A j w (s : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent B j (transverseSlice s w) : ℂ) :=
    eventually_eventually_nhds.2 hLift
  have hclosed (i : Fin 2) : meridionalPartial (traceMode m (A 2)) i =ᶠ[𝓝 0]
      fun w => d * traceMode m (A i.castSucc) w := by
    filter_upwards [hA,hL,hVac] with w hw hLiftw hv
    exact modal_closedness_of_physical_curl m w A (hw 2) hLiftw (fun s => (hv s).1)
      (fun s => (hv s).2.1) i
  have hRcont : ContinuousAt meridionalRadius 0 :=
    (continuous_const.add (continuous_apply 0)).continuousAt
  have hR : ∀ᶠ w : Transverse in 𝓝 0, meridionalRadius w ≠ 0 :=
    hRcont.eventually_ne (by simp [meridionalRadius])
  have hdiv : modalCovectorDivergence d (traceMode m (A 0)) (traceMode m (A 1))
      (traceMode m (A 2)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hA,hL,hVac,hR] with w hw hLiftw hv hRw
    exact mode_divergence_of_physical_divergence m w A hw hLiftw (fun s => (hv s).1)
      (fun s => (hv s).2.2) hRw
  exact modalPotential_of_closed_divFree d x hd hf hMode4
    (hclosed 0) (hclosed 1) hdiv

/-- The periodic trace formulation of the vacuum modal potential. -/
theorem modalPotential_of_periodic_vacuum (m : ℤ) (hm : m ≠ 0) {B : Vec3 ℝ → Vec3 ℝ}
    (A : Fin 3 → Transverse → ToroidalTrace) (hA4 : ContDiffAt ℝ 4 (A 2) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ v : Transverse in 𝓝 0, ∀ (j : Fin 3) (s : ℝ),
      A j v (s : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent B j (transverseSlice s v) : ℂ))
    (hVac : ∀ᶠ w : Transverse in 𝓝 0, ∀ s : ℝ,
      DifferentiableAt ℝ B (centeredCylindricalChart (transverseSlice s w)) ∧
        curl B (centeredCylindricalChart (transverseSlice s w)) = 0 ∧
        divergence B (centeredCylindricalChart (transverseSlice s w)) = 0) :
    let d := (m : ℂ)*Complex.I
    let V := fun w => traceMode m (A 2) w / d
    ContDiffAt ℝ 4 V 0 ∧ meridionalPartial V 0 =ᶠ[𝓝 0] traceMode m (A 0) ∧
      meridionalPartial V 1 =ᶠ[𝓝 0] traceMode m (A 1) ∧
      complexModalEquation ((m : ℝ)^2) V =ᶠ[𝓝 0] 0 :=
  modalPotential_of_periodic_vacuum_of_modalRegular m hm A (traceMode_smooth m hA4) hA hLift hVac

end
end GarrenBoozer.Vacuum
