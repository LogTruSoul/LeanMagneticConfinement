import GarrenBoozer.NearAxis.FrenetFromCurve
import GarrenBoozer.Geometry.CircularAxis

namespace GarrenBoozer.NearAxis

open Geometry Matrix Filter
open scoped Topology

noncomputable section

private theorem acceleration_frenetExpansion {γ : ℝ → Vec3 ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s)
    (hSpeed : 0 < deriv γ s ⬝ᵥ deriv γ s)
    (hCurv : 0 < deriv (curveAxisTangent γ) s ⬝ᵥ deriv (curveAxisTangent γ) s) :
    let L := curveAxisSpeed γ s
    let ν := curveVectorLength (deriv (curveAxisTangent γ) s)
    deriv (deriv γ) s = deriv (curveAxisSpeed γ) s • curveAxisTangent γ s +
      (L*ν) • curveAxisNormal γ s := by
  intro L ν
  let T := curveAxisTangent γ
  let N := curveAxisNormal γ
  have hV : ContDiffAt ℝ 2 (deriv γ) s := hγ.derivWithin (by norm_num)
  have hL : ContDiffAt ℝ 2 (curveAxisSpeed γ) s := contDiffAt_curveVectorLength hV hSpeed
  obtain ⟨_,_,_,hT',_,_⟩ := curveAxisFrenet_of_contDiff s hγ hSpeed hCurv
  have hVel : ∀ᶠ t in 𝓝 s, 0 < deriv γ t ⬝ᵥ deriv γ t := by
    have hC : ContinuousAt (fun t => deriv γ t ⬝ᵥ deriv γ t) s :=
      (hasDerivAt_frameDot (hV.differentiableAt (by norm_num)).hasDerivAt
        (hV.differentiableAt (by norm_num)).hasDerivAt).continuousAt
    exact hC.eventually (Ioi_mem_nhds hSpeed)
  have he : deriv γ =ᶠ[𝓝 s] fun t => curveAxisSpeed γ t • T t :=
    hVel.mono (fun _ ht => (curveVectorLength_smul_unit ht).symm)
  have hK : L*curveAxisCurvature γ s = ν := by
    change L*(ν/L) = ν
    have h : L ≠ 0 := (Real.sqrt_pos.2 hSpeed).ne'
    field_simp
  have hVA := (hL.differentiableAt (by norm_num)).hasDerivAt.smul hT'
  have hA := hVA.congr_of_eventuallyEq he
  have h := hA.deriv
  change _ = L • ((L*curveAxisCurvature γ s) • N s) + _ at h
  rwa [hK, smul_smul, add_comm] at h

theorem crossVelocity_acceleration {γ : ℝ → Vec3 ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s)
    (hSpeed : 0 < deriv γ s ⬝ᵥ deriv γ s)
    (hCurv : 0 < deriv (curveAxisTangent γ) s ⬝ᵥ deriv (curveAxisTangent γ) s) :
    let L := curveAxisSpeed γ s
    let ν := curveVectorLength (deriv (curveAxisTangent γ) s)
    deriv γ s ⨯₃ deriv (deriv γ) s = (L^2*ν) • curveAxisBinormal γ s := by
  intro L ν
  let T := curveAxisTangent γ
  let N := curveAxisNormal γ
  rw [(curveAxisFrenet_of_contDiff s hγ hSpeed hCurv).2.2.1.deriv,
    acceleration_frenetExpansion hγ hSpeed hCurv]
  change (L • T s) ⨯₃ ((deriv (curveAxisSpeed γ) s) • T s + (L*ν) • N s) =
    (L^2*ν) • (T s ⨯₃ N s)
  ext i
  fin_cases i <;> simp [cross_apply, smul_eq_mul] <;> ring

theorem crossVelocity_acceleration_positive {γ : ℝ → Vec3 ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s)
    (hSpeed : 0 < deriv γ s ⬝ᵥ deriv γ s)
    (hCurv : 0 < deriv (curveAxisTangent γ) s ⬝ᵥ deriv (curveAxisTangent γ) s) :
    let C := deriv γ s ⨯₃ deriv (deriv γ) s
    0 < C ⬝ᵥ C := by
  intro C
  let L := curveAxisSpeed γ s
  let ν := curveVectorLength (deriv (curveAxisTangent γ) s)
  let B := curveAxisBinormal γ s
  have hL : 0 < L := Real.sqrt_pos.2 hSpeed
  have hν : 0 < ν := Real.sqrt_pos.2 hCurv
  have hOrth := (curveAxisFrenet_of_contDiff s hγ hSpeed hCurv).1
  have hB : B ⬝ᵥ B = 1 := by
    have h := congrFun (congrFun hOrth (1 : Fin 3)) (1 : Fin 3)
    simpa [B, frenetBasisColumns, Matrix.mul_apply, dotProduct, Function.swap] using h
  have hC : C = (L^2*ν) • B := crossVelocity_acceleration hγ hSpeed hCurv
  rw [hC, dotProduct_smul, smul_dotProduct, hB, smul_eq_mul, smul_eq_mul]
  positivity

/-- The curvature from the Frenet frame agrees with the invariant
velocity–acceleration formula used in the circular variation proof. -/
theorem curveAxisCurvature_eq_of_derivatives {γ : ℝ → Vec3 ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s)
    (hSpeed : 0 < deriv γ s ⬝ᵥ deriv γ s)
    (hCurv : 0 < deriv (curveAxisTangent γ) s ⬝ᵥ deriv (curveAxisTangent γ) s) :
    curveAxisCurvature γ s = curvatureOfDerivatives (deriv γ s) (deriv (deriv γ) s) := by
  let L := curveAxisSpeed γ s
  let ν := curveVectorLength (deriv (curveAxisTangent γ) s)
  let B := curveAxisBinormal γ s
  have hL : 0 < L := Real.sqrt_pos.2 hSpeed
  have hν : 0 < ν := Real.sqrt_pos.2 hCurv
  have hOrth := (curveAxisFrenet_of_contDiff s hγ hSpeed hCurv).1
  have hB : B ⬝ᵥ B = 1 := by
    have hh := congrFun (congrFun hOrth (1 : Fin 3)) (1 : Fin 3)
    simpa [B, frenetBasisColumns, Matrix.mul_apply, dotProduct, Function.swap] using hh
  have hCross := crossVelocity_acceleration hγ hSpeed hCurv
  change deriv γ s ⨯₃ deriv (deriv γ) s = (L^2*ν) • B at hCross
  unfold curvatureOfDerivatives
  rw [hCross, dotProduct_smul, smul_dotProduct, hB, smul_eq_mul, smul_eq_mul, mul_one,
    ← pow_two, Real.sqrt_sq (by positivity : 0 ≤ L^2*ν)]
  change ν/L = L^2*ν/L^3
  field_simp

/-- The torsion of the reconstructed Frenet frame is the invariant
third-derivative expression. Together with the curvature identity this
connects the geometric residual coefficients to the actual axis variation. -/
theorem curveAxisTorsion_eq_of_derivatives {γ : ℝ → Vec3 ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s)
    (hSpeed : 0 < deriv γ s ⬝ᵥ deriv γ s)
    (hCurv : 0 < deriv (curveAxisTangent γ) s ⬝ᵥ deriv (curveAxisTangent γ) s) :
    curveAxisTorsion γ s = torsionOfDerivatives (deriv γ s) (deriv (deriv γ) s)
      (deriv (deriv (deriv γ)) s) := by
  let L := curveAxisSpeed γ
  let T := curveAxisTangent γ
  let N := curveAxisNormal γ
  let B := curveAxisBinormal γ
  let ν := fun t => curveVectorLength (deriv T t)
  let μ := fun t => L t * ν t
  let speedDerivative := deriv L
  have hV : ContDiffAt ℝ 2 (deriv γ) s := hγ.derivWithin (by norm_num)
  have hL : ContDiffAt ℝ 2 L s := contDiffAt_curveVectorLength hV hSpeed
  have hT : ContDiffAt ℝ 2 T s := contDiffAt_unitCurveVector hV hSpeed
  have hTd : ContDiffAt ℝ 1 (deriv T) s := hT.derivWithin (by norm_num)
  have hμ : ContDiffAt ℝ 1 μ s := (hL.of_le (by norm_num)).mul (contDiffAt_curveVectorLength hTd hCurv)
  have hSpeedDerivative : ContDiffAt ℝ 1 speedDerivative s := hL.derivWithin (by norm_num)
  obtain ⟨hOrth,_,_,hT',hN',_⟩ := curveAxisFrenet_of_contDiff s hγ hSpeed hCurv
  have hB : B s ⬝ᵥ B s = 1 := by
    have hh := congrFun (congrFun hOrth (1 : Fin 3)) (1 : Fin 3)
    simpa [B, frenetBasisColumns, Matrix.mul_apply, dotProduct, Function.swap] using hh
  have hBN : B s ⬝ᵥ N s = 0 := (dotProduct_comm _ _).trans (dot_cross_self _ _)
  have hBT : B s ⬝ᵥ T s = 0 := (dotProduct_comm _ _).trans (dot_self_cross _ _)
  have hPositive {f : ℝ → Vec3 ℝ} {k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f s) (hk : k ≠ 0)
      (hp : 0 < f s ⬝ᵥ f s) : ∀ᶠ t in 𝓝 s, 0 < f t ⬝ᵥ f t := by
    have hD := (hf.differentiableAt hk).hasDerivAt
    exact (hasDerivAt_frameDot hD hD).continuousAt.eventually (Ioi_mem_nhds hp)
  have hAccel : deriv (deriv γ) =ᶠ[𝓝 s] fun t => speedDerivative t • T t + μ t • N t := by
    filter_upwards [hγ.eventually (by norm_num), hPositive hV (by norm_num) hSpeed,
      hPositive hTd (by norm_num) hCurv] with t ht hv hn
    exact acceleration_frenetExpansion ht hv hn
  have hD₁ := ((hSpeedDerivative.differentiableAt (by norm_num)).hasDerivAt.smul hT')
  have hD₂ := (hμ.differentiableAt (by norm_num)).hasDerivAt.smul hN'.differentiableAt.hasDerivAt
  have hJ := ((hD₁.add hD₂).congr_of_eventuallyEq hAccel).deriv
  have hBJ : B s ⬝ᵥ deriv (deriv (deriv γ)) s = μ s * (B s ⬝ᵥ deriv N s) := by
    rw [hJ]
    change B s ⬝ᵥ
        (speedDerivative s • (L s * curveAxisCurvature γ s) • N s +
          deriv speedDerivative s • T s + (μ s • deriv N s + deriv μ s • N s)) = _
    simp [dotProduct_add, dotProduct_smul, hBT, hBN, smul_eq_mul]
  have hCross := crossVelocity_acceleration hγ hSpeed hCurv
  change deriv γ s ⨯₃ deriv (deriv γ) s = (L s^2*ν s) • B s at hCross
  unfold torsionOfDerivatives
  rw [hCross, smul_dotProduct, dotProduct_smul, smul_dotProduct, hB, hBJ]
  have hL₀ : L s ≠ 0 := (Real.sqrt_pos.2 hSpeed).ne'
  have hν₀ : ν s ≠ 0 := (Real.sqrt_pos.2 hCurv).ne'
  change (B s ⬝ᵥ deriv N s)/L s =
    ((L s^2*ν s)*(L s*ν s*(B s ⬝ᵥ deriv N s))) / ((L s^2*ν s)*((L s^2*ν s)*1))
  field_simp

end

end GarrenBoozer.NearAxis
