import GarrenBoozer.Geometry.AxisymmetricBoozerReference
import GarrenBoozer.Foundations.CompactSpatialDerivativeTraces
import GarrenBoozer.NearAxis.FrenetInvariants

open Filter Topology Matrix

namespace GarrenBoozer.Geometry

open NearAxis

noncomputable section

/-- Differentiation of an ordinary angular derivative in the family
parameter commutes under the finite compact spatial trace norms. -/
theorem hasDerivAt_angularDeriv_of_compactFamily
    {γ : ℝ → ℝ → Vec3 ℝ} {t : ℝ} {n k : ℕ}
    (h : CompactSpatialDerivativeTracesAt n γ 0 t) (hk : k ≤ n) :
    HasDerivAt (fun δ => iteratedDeriv k (γ δ) t)
      (iteratedDeriv k (fun θ => deriv (fun δ => γ δ θ) 0) t) 0 := by
  let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) (Vec3 ℝ) (fun _ => 1)
  have hD := h.hasDerivAt_iteratedFDeriv k hk
  simpa only [iteratedDeriv_eq_iteratedFDeriv,E,ContinuousMultilinearMap.apply_apply] using
    hasDerivAt_linear_comp (F := ℝ [×k]→L[ℝ] Vec3 ℝ) (G := Vec3 ℝ)
      (f := fun δ => iteratedFDeriv ℝ k (γ δ) t) (δ := 0) E hD

private theorem toroidalRotation_cross (t : ℝ) (u v : Vec3 ℝ) :
    toroidalRotation t u ⨯₃ toroidalRotation t v = toroidalRotation t (u ⨯₃ v) := by
  ext i
  fin_cases i <;> simp [toroidalRotation,cross_apply]
  · ring
  · ring
  · linear_combination (u 0*v 1-u 1*v 0)*Real.sin_sq_add_cos_sq t

private theorem curvatureOfDerivatives_rotate (t : ℝ) (v a : Vec3 ℝ) :
    curvatureOfDerivatives (toroidalRotation t v) (toroidalRotation t a) = curvatureOfDerivatives v a := by
  simp only [curvatureOfDerivatives,toroidalRotation_cross,toroidalRotation_dot]

private theorem torsionOfDerivatives_rotate (t : ℝ) (v a j : Vec3 ℝ) :
    torsionOfDerivatives (toroidalRotation t v) (toroidalRotation t a) (toroidalRotation t j) =
      torsionOfDerivatives v a j := by
  simp only [torsionOfDerivatives,toroidalRotation_cross,toroidalRotation_dot]

private theorem toroidalRotation_neg_radial (t : ℝ) :
    toroidalRotation (-t) (circleRadial t) = basisU := by
  ext i
  fin_cases i <;> simp [toroidalRotation,circleRadial,basisU]
  · nlinarith [Real.sin_sq_add_cos_sq t]
  · ring

private theorem toroidalRotation_neg_tangent (t : ℝ) :
    toroidalRotation (-t) (circleTangent t) = basisV := by
  ext i
  fin_cases i <;> simp [toroidalRotation,circleTangent,basisV]
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq t]

private theorem toroidalRotation_vertical (t : ℝ) :
    toroidalRotation t basisPhi = basisPhi := by
  ext i
  fin_cases i <;> simp [toroidalRotation,basisPhi]

private theorem toroidalRotation_neg_cylindricalVector (F H G : ℝ → ℝ) (t : ℝ) :
    toroidalRotation (-t) (cylindricalVector F H G t) = ![F t,H t,G t] := by
  change toroidalRotation (-t) (F t • circleRadial t + H t • circleTangent t + G t • basisPhi) = _
  rw [← toroidalRotationCLM_apply,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [toroidalRotationCLM_apply,toroidalRotation_neg_radial,
    toroidalRotation_neg_tangent,toroidalRotation_vertical]
  ext i
  fin_cases i <;> simp [basisU,basisV,basisPhi]

private theorem circular_axis_iteratedDeriv₁ (t : ℝ) : iteratedDeriv 1 circleRadial t = circleTangent t := by
  simpa [iteratedDeriv_one] using (hasDerivAt_circleRadial t).deriv

private theorem circular_axis_iteratedDeriv₂ (t : ℝ) : iteratedDeriv 2 circleRadial t = -circleRadial t := by
  change iteratedDeriv (1+1) circleRadial t = _
  rw [iteratedDeriv_succ,funext circular_axis_iteratedDeriv₁]
  exact (hasDerivAt_circleTangent t).deriv

private theorem circular_axis_iteratedDeriv₃ (t : ℝ) : iteratedDeriv 3 circleRadial t = -circleTangent t := by
  change iteratedDeriv (2+1) circleRadial t = _
  rw [iteratedDeriv_succ,funext circular_axis_iteratedDeriv₂]
  exact ((hasDerivAt_circleRadial t).neg).deriv

private theorem curvatureVariation_at_circle_azimuth
    {V A : ℝ → Vec3 ℝ} {dV dA : Vec3 ℝ} (t : ℝ)
    (hV : HasDerivAt V dV 0) (hA : HasDerivAt A dA 0)
    (hV₀ : V 0 = circleTangent t) (hA₀ : A 0 = -circleRadial t) :
    HasDerivAt (fun δ => curvatureOfDerivatives (V δ) (A δ))
      (-toroidalRotation (-t) dA 0 - 2 * toroidalRotation (-t) dV 1) 0 := by
  let R := toroidalRotationCLM (-t)
  have hV' : HasDerivAt (R ∘ V) (R dV) 0 := R.hasFDerivAt.comp_hasDerivAt 0 hV
  have hA' : HasDerivAt (R ∘ A) (R dA) 0 := R.hasFDerivAt.comp_hasDerivAt 0 hA
  have hv0 : (R ∘ V) 0 = basisV := by
    simp only [Function.comp_apply,hV₀,R,toroidalRotationCLM_apply,toroidalRotation_neg_tangent]
  have ha0 : (R ∘ A) 0 = -basisU := by
    change R (A 0) = _
    rw [hA₀,map_neg]
    simp only [R,toroidalRotationCLM_apply,toroidalRotation_neg_radial]
  have h := curvatureVariation_at_circle hV' hA' hv0 ha0
  simpa only [Function.comp_apply,R,toroidalRotationCLM_apply,curvatureOfDerivatives_rotate] using h

private theorem torsionVariation_at_circle_azimuth
    {V A J : ℝ → Vec3 ℝ} {dV dA dJ : Vec3 ℝ} (t : ℝ)
    (hV : HasDerivAt V dV 0) (hA : HasDerivAt A dA 0) (hJ : HasDerivAt J dJ 0)
    (hV₀ : V 0 = circleTangent t) (hA₀ : A 0 = -circleRadial t) (hJ₀ : J 0 = -circleTangent t) :
    HasDerivAt (fun δ => torsionOfDerivatives (V δ) (A δ) (J δ)) (dJ 2+dV 2) 0 := by
  let R := toroidalRotationCLM (-t)
  have hV' : HasDerivAt (R ∘ V) (R dV) 0 := R.hasFDerivAt.comp_hasDerivAt 0 hV
  have hA' : HasDerivAt (R ∘ A) (R dA) 0 := R.hasFDerivAt.comp_hasDerivAt 0 hA
  have hJ' : HasDerivAt (R ∘ J) (R dJ) 0 := R.hasFDerivAt.comp_hasDerivAt 0 hJ
  have hv0 : (R ∘ V) 0 = basisV := by
    simp only [Function.comp_apply,hV₀,R,toroidalRotationCLM_apply,toroidalRotation_neg_tangent]
  have ha0 : (R ∘ A) 0 = -basisU := by
    change R (A 0) = _
    rw [hA₀,map_neg]
    simp only [R,toroidalRotationCLM_apply,toroidalRotation_neg_radial]
  have hj0 : (R ∘ J) 0 = -basisV := by
    change R (J 0) = _
    rw [hJ₀,map_neg]
    simp only [R,toroidalRotationCLM_apply,toroidalRotation_neg_tangent]
  have h := torsionVariation_at_circle hV' hA' hJ' hv0 ha0 hj0
  simp only [Function.comp_apply,R,toroidalRotationCLM_apply,torsionOfDerivatives_rotate] at h
  exact h

/-- The actual first curvature and torsion variations of an arbitrary
finite-regularity circular-axis family, at its original toroidal angle.
Only the compact trace norm is used to commute the finite derivatives. -/
theorem curvatureTorsion_variation_of_compactFamily
    {γ : ℝ → ℝ → Vec3 ℝ} (hRef : γ 0 = circleRadial) (t : ℝ)
    (hTrace : CompactSpatialDerivativeTracesAt 3 γ 0 t) :
    let η := fun θ => deriv (fun δ => γ δ θ) 0
    HasDerivAt (fun δ => curvatureOfDerivatives (iteratedDeriv 1 (γ δ) t) (iteratedDeriv 2 (γ δ) t))
      (-toroidalRotation (-t) (iteratedDeriv 2 η t) 0-2*toroidalRotation (-t) (iteratedDeriv 1 η t) 1) 0 ∧
    HasDerivAt (fun δ => torsionOfDerivatives (iteratedDeriv 1 (γ δ) t) (iteratedDeriv 2 (γ δ) t)
      (iteratedDeriv 3 (γ δ) t)) (iteratedDeriv 3 η t 2+iteratedDeriv 1 η t 2) 0 := by
  intro η
  have h₁ := hasDerivAt_angularDeriv_of_compactFamily hTrace (by decide : 1 ≤ 3)
  have h₂ := hasDerivAt_angularDeriv_of_compactFamily hTrace (by decide : 2 ≤ 3)
  have h₃ := hasDerivAt_angularDeriv_of_compactFamily hTrace (by decide : 3 ≤ 3)
  have hV : iteratedDeriv 1 (γ 0) t = circleTangent t := hRef ▸ circular_axis_iteratedDeriv₁ t
  have hA : iteratedDeriv 2 (γ 0) t = -circleRadial t := hRef ▸ circular_axis_iteratedDeriv₂ t
  have hJ : iteratedDeriv 3 (γ 0) t = -circleTangent t := hRef ▸ circular_axis_iteratedDeriv₃ t
  exact ⟨curvatureVariation_at_circle_azimuth t h₁ h₂ hV hA,
    torsionVariation_at_circle_azimuth t h₁ h₂ h₃ hV hA hJ⟩

/-- The radial, tangential and vertical displacement components in the
actual rotating frame of the circular reference. -/
def circularDisplacementComponents (η : ℝ → Vec3 ℝ) (t : ℝ) : Vec3 ℝ :=
  toroidalRotation (-t) (η t)

theorem circularDisplacementComponents_contDiff {η : ℝ → Vec3 ℝ} {n : WithTop ℕ∞}
    (hη : ContDiff ℝ n η) : ContDiff ℝ n (circularDisplacementComponents η) := by
  have hP (i : Fin 3) := contDiff_pi.mp hη i
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [circularDisplacementComponents,toroidalRotation] <;> fun_prop

theorem cylindricalVector_circularDisplacementComponents (η : ℝ → Vec3 ℝ) :
    cylindricalVector (fun t => circularDisplacementComponents η t 0)
      (fun t => circularDisplacementComponents η t 1) (fun t => circularDisplacementComponents η t 2) = η := by
  funext t
  ext i
  fin_cases i <;>
    simp [cylindricalVector,circularDisplacementComponents,toroidalRotation,circleRadial,
      circleTangent,basisPhi,smul_eq_mul]
  · linear_combination η t 0 * Real.sin_sq_add_cos_sq t
  · linear_combination η t 1 * Real.sin_sq_add_cos_sq t

private theorem deriv_cylindricalVector {F H G : ℝ → ℝ}
    (hF : Differentiable ℝ F) (hH : Differentiable ℝ H) (hG : Differentiable ℝ G) :
    deriv (cylindricalVector F H G) = cylindricalVector (deriv F - H) (deriv H + F) (deriv G) := by
  funext t
  exact (hasDerivAt_cylindricalVector (hF t).hasDerivAt (hH t).hasDerivAt (hG t).hasDerivAt).deriv

private theorem circularDisplacement_azimuth_derivatives {η : ℝ → Vec3 ℝ}
    (hη : ContDiff ℝ 3 η) (t : ℝ) :
    let c := circularDisplacementComponents η
    let F := fun t => c t 0
    let H := fun t => c t 1
    let G := fun t => c t 2
    toroidalRotation (-t) (iteratedDeriv 1 η t) 1 = deriv H t + F t ∧
    toroidalRotation (-t) (iteratedDeriv 2 η t) 0 = iteratedDeriv 2 F t - 2*deriv H t - F t ∧
    iteratedDeriv 1 η t 2 = iteratedDeriv 1 G t ∧ iteratedDeriv 3 η t 2 = iteratedDeriv 3 G t := by
  intro c F H G
  have hc := contDiff_pi.mp (circularDisplacementComponents_contDiff hη)
  have hF : ContDiff ℝ 3 F := hc 0
  have hH : ContDiff ℝ 3 H := hc 1
  have hG : ContDiff ℝ 3 G := hc 2
  have hdF := hF.differentiable (by norm_num)
  have hdH := hH.differentiable (by norm_num)
  have hdG := hG.differentiable (by norm_num)
  have hηEq : cylindricalVector F H G = η := cylindricalVector_circularDisplacementComponents η
  have hdη : deriv η = cylindricalVector (deriv F-H) (deriv H+F) (deriv G) := by
    rw [← hηEq,deriv_cylindricalVector hdF hdH hdG]
  have hF' : ContDiff ℝ 2 (deriv F) := hF.deriv'
  have hH' : ContDiff ℝ 2 (deriv H) := hH.deriv'
  have hG' : ContDiff ℝ 2 (deriv G) := hG.deriv'
  have hdF' := hF'.differentiable (by norm_num)
  have hdH' := hH'.differentiable (by norm_num)
  have hdG' := hG'.differentiable (by norm_num)
  have hddη : iteratedDeriv 2 η =
      cylindricalVector (deriv (deriv F-H) - (deriv H+F))
        (deriv (deriv H+F) + (deriv F-H)) (deriv (deriv G)) := by
    change iteratedDeriv (1+1) η = _
    rw [iteratedDeriv_succ,iteratedDeriv_one,hdη,deriv_cylindricalVector
      (hdF'.sub hdH) (hdH'.add hdF) hdG']
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have hV : G = P ∘ η := rfl
  have hVert (k : ℕ) (hk : k ≤ 3) : iteratedDeriv k η t 2 = iteratedDeriv k G t := by
    rw [hV,iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
      P.iteratedFDeriv_comp_left hη.contDiffAt (by exact_mod_cast hk)]
    rfl
  refine ⟨?_,?_,hVert 1 (by decide),hVert 3 (by decide)⟩
  · rw [iteratedDeriv_one,hdη,toroidalRotation_neg_cylindricalVector]
    rfl
  · rw [hddη,toroidalRotation_neg_cylindricalVector]
    change deriv (deriv F-H) t-(deriv H t+F t) = iteratedDeriv 2 F t-2*deriv H t-F t
    rw [deriv_sub (hdF' t) (hdH t),show iteratedDeriv 2 F t = deriv (deriv F) t from by
      change iteratedDeriv (1+1) F t = _
      rw [iteratedDeriv_succ,iteratedDeriv_one]]
    ring

/-- The actual curvature and torsion of a finite-regularity circular-axis
family have the classical first variations in the actual radial and
vertical displacement components, for every toroidal angle. -/
theorem curveAxis_curvatureTorsion_firstVariation
    {γ : ℝ → ℝ → Vec3 ℝ} (hRef : γ 0 = circleRadial)
    (hTrace : ∀ t : ℝ, CompactSpatialDerivativeTracesAt 3 γ 0 t)
    (hRegular : ∀ t : ℝ, ∀ᶠ δ in 𝓝 0,
      0 < deriv (γ δ) t ⬝ᵥ deriv (γ δ) t ∧
      0 < deriv (curveAxisTangent (γ δ)) t ⬝ᵥ deriv (curveAxisTangent (γ δ)) t) (t : ℝ) :
    let η := fun θ => deriv (fun δ => γ δ θ) 0
    let F := fun θ => circularDisplacementComponents η θ 0
    let G := fun θ => circularDisplacementComponents η θ 2
    HasDerivAt (fun δ => curveAxisCurvature (γ δ) t) (-iteratedDeriv 2 F t-F t) 0 ∧
      HasDerivAt (fun δ => curveAxisTorsion (γ δ) t) (iteratedDeriv 3 G t+iteratedDeriv 1 G t) 0 := by
  intro η F G
  let h := hTrace t
  let : CompactSpace h.spatialDomain := h.spatialCompact
  have hNear : ∀ᶠ δ in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 (γ δ) t := by
    filter_upwards [h.parameterOpen.mem_nhds h.parameterMember] with δ hd
    exact h.data.spatialRegular δ hd t (mem_of_mem_nhds h.spatialNeighborhood)
  have hη : ContDiff ℝ 3 η :=
    contDiff_iff_contDiffAt.mpr (fun θ => (hTrace θ).contDiffAt_parameterVariation)
  have hShape := circularDisplacement_azimuth_derivatives hη t
  have hData := curvatureTorsion_variation_of_compactFamily hRef t h
  have hCurv : (fun δ => curveAxisCurvature (γ δ) t) =ᶠ[𝓝 0]
      fun δ => curvatureOfDerivatives (iteratedDeriv 1 (γ δ) t) (iteratedDeriv 2 (γ δ) t) := by
    filter_upwards [hNear,hRegular t] with δ hd hr
    change curveAxisCurvature (γ δ) t = _
    change _ = curvatureOfDerivatives (iteratedDeriv 1 (γ δ) t) (iteratedDeriv (1+1) (γ δ) t)
    rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
    exact curveAxisCurvature_eq_of_derivatives hd hr.1 hr.2
  have hTor : (fun δ => curveAxisTorsion (γ δ) t) =ᶠ[𝓝 0]
      fun δ => torsionOfDerivatives (iteratedDeriv 1 (γ δ) t) (iteratedDeriv 2 (γ δ) t) (iteratedDeriv 3 (γ δ) t) := by
    filter_upwards [hNear,hRegular t] with δ hd hr
    change curveAxisTorsion (γ δ) t =
      torsionOfDerivatives (iteratedDeriv 1 (γ δ) t) (iteratedDeriv (1+1) (γ δ) t)
        (iteratedDeriv ((1+1)+1) (γ δ) t)
    rw [iteratedDeriv_succ (n := 1+1),iteratedDeriv_succ (n := 1),iteratedDeriv_one]
    exact curveAxisTorsion_eq_of_derivatives hd hr.1 hr.2
  constructor
  · apply (hData.1.congr_of_eventuallyEq hCurv).congr_deriv
    rw [hShape.1,hShape.2.1]
    ring
  · apply (hData.2.congr_of_eventuallyEq hTor).congr_deriv
    rw [hShape.2.2.1,hShape.2.2.2]

end
end GarrenBoozer.Geometry
