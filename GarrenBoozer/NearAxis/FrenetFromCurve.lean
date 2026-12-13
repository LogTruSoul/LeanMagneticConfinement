import GarrenBoozer.NearAxis.FrenetKinematics
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace GarrenBoozer.NearAxis

open Geometry Matrix Filter
open scoped Topology

noncomputable section

def curveVectorLength (v : Vec3 ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

def unitCurveVector (v : Vec3 ℝ) : Vec3 ℝ := (curveVectorLength v)⁻¹ • v

def curveAxisSpeed (γ : ℝ → Vec3 ℝ) (s : ℝ) : ℝ := curveVectorLength (deriv γ s)

def curveAxisTangent (γ : ℝ → Vec3 ℝ) (s : ℝ) : Vec3 ℝ := unitCurveVector (deriv γ s)

def curveAxisNormal (γ : ℝ → Vec3 ℝ) (s : ℝ) : Vec3 ℝ :=
  unitCurveVector (deriv (curveAxisTangent γ) s)

def curveAxisBinormal (γ : ℝ → Vec3 ℝ) (s : ℝ) : Vec3 ℝ :=
  curveAxisTangent γ s ⨯₃ curveAxisNormal γ s

def curveAxisCurvature (γ : ℝ → Vec3 ℝ) (s : ℝ) : ℝ :=
  curveVectorLength (deriv (curveAxisTangent γ) s) / curveAxisSpeed γ s

def curveAxisTorsion (γ : ℝ → Vec3 ℝ) (s : ℝ) : ℝ :=
  (curveAxisBinormal γ s ⬝ᵥ deriv (curveAxisNormal γ) s) / curveAxisSpeed γ s

private theorem unitCurveVector_unit {v : Vec3 ℝ} (hv : 0 < v ⬝ᵥ v) :
    unitCurveVector v ⬝ᵥ unitCurveVector v = 1 := by
  have hp : 0 < curveVectorLength v := Real.sqrt_pos.2 hv
  have hq : curveVectorLength v ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv.le
  rw [unitCurveVector, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hq]
  field_simp

theorem curveVectorLength_smul_unit {v : Vec3 ℝ} (hv : 0 < v ⬝ᵥ v) :
    curveVectorLength v • unitCurveVector v = v := by
  have hLen : curveVectorLength v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  rw [unitCurveVector, smul_smul, mul_inv_cancel₀ hLen, one_smul]

private theorem contDiffAt_curveDotSelf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Vec3 ℝ} {s : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f s) : ContDiffAt ℝ n (fun t => f t ⬝ᵥ f t) s := by
  simp only [dotProduct]
  apply ContDiffAt.sum
  intro i _
  let E : Vec3 ℝ →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  exact (E.contDiff.contDiffAt.comp s hf).mul (E.contDiff.contDiffAt.comp s hf)

theorem contDiffAt_curveVectorLength {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Vec3 ℝ} {s : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f s) (hp : 0 < f s ⬝ᵥ f s) :
    ContDiffAt ℝ n (fun t => curveVectorLength (f t)) s :=
  (contDiffAt_curveDotSelf hf).sqrt hp.ne'

theorem contDiffAt_unitCurveVector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Vec3 ℝ} {s : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f s) (hp : 0 < f s ⬝ᵥ f s) :
    ContDiffAt ℝ n (fun t => unitCurveVector (f t)) s :=
  ((contDiffAt_curveVectorLength hf hp).inv (Real.sqrt_pos.2 hp).ne').smul hf

/-- Construct the Frenet frame and prove its equations from the derivatives
of an actual finite-regularity curve at a regular point of positive curvature.
The angular speed is allowed to vary. -/
theorem curveAxisFrenet_of_contDiff {γ : ℝ → Vec3 ℝ} (s : ℝ)
    (hγ : ContDiffAt ℝ 3 γ s) (hSpeed : 0 < deriv γ s ⬝ᵥ deriv γ s)
    (hCurv : 0 < deriv (curveAxisTangent γ) s ⬝ᵥ deriv (curveAxisTangent γ) s) :
    let T := curveAxisTangent γ
    let N := curveAxisNormal γ
    let B := curveAxisBinormal γ
    let L := curveAxisSpeed γ s
    let κ := curveAxisCurvature γ s
    let τ := curveAxisTorsion γ s
    let F := frenetBasisColumns (N s) (B s) (T s)
    Fᵀ * F = 1 ∧ F.det = 1 ∧
      HasDerivAt γ (L • T s) s ∧
      HasDerivAt T ((L*κ) • N s) s ∧
      HasDerivAt N ((L*τ) • B s-(L*κ) • T s) s ∧
      HasDerivAt B ((-L*τ) • N s) s := by
  intro T N B L κ τ F
  have hVel : ContDiffAt ℝ 2 (deriv γ) s := hγ.derivWithin (by norm_num)
  have hT : ContDiffAt ℝ 2 T s := contDiffAt_unitCurveVector hVel hSpeed
  have hTd : ContDiffAt ℝ 1 (deriv T) s := hT.derivWithin (by norm_num)
  have hN : ContDiffAt ℝ 1 N s := contDiffAt_unitCurveVector hTd hCurv
  have hTT : ∀ᶠ t in 𝓝 s, T t ⬝ᵥ T t = 1 :=
    ((contDiffAt_curveDotSelf hVel).continuousAt.eventually (Ioi_mem_nhds hSpeed)).mono
      (fun _ h => unitCurveVector_unit h)
  have hNN : ∀ᶠ t in 𝓝 s, N t ⬝ᵥ N t = 1 :=
    ((contDiffAt_curveDotSelf hTd).continuousAt.eventually (Ioi_mem_nhds hCurv)).mono
      (fun _ h => unitCurveVector_unit h)
  have hTN : ∀ᶠ t in 𝓝 s, T t ⬝ᵥ N t = 0 := by
    filter_upwards [hT.eventually (by norm_num), hTT.eventually_nhds] with t ht hUnit
    have he : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 t] fun z => T z ⬝ᵥ T z :=
      hUnit.mono (fun _ h => h.symm)
    have hD := (ht.differentiableAt (by norm_num)).hasDerivAt
    have hd := ((hasDerivAt_frameDot hD hD).congr_of_eventuallyEq he).unique (hasDerivAt_const t (1 : ℝ))
    rw [dotProduct_comm (deriv T t) (T t)] at hd
    have hZero : T t ⬝ᵥ deriv T t = 0 := by linarith
    change T t ⬝ᵥ ((curveVectorLength (deriv T t))⁻¹ • deriv T t) = 0
    rw [dotProduct_smul, hZero, smul_zero]
  have hL : 0 < L := Real.sqrt_pos.2 hSpeed
  have hκL : L*κ = curveVectorLength (deriv T s) := by
    change L*(curveVectorLength (deriv T s)/L) = _
    field_simp
  have hτL : L*τ = B s ⬝ᵥ deriv N s := by
    change L*((B s ⬝ᵥ deriv N s)/L) = _
    field_simp
  have hΓ := (hγ.differentiableAt (by norm_num)).hasDerivAt.congr_deriv
    (curveVectorLength_smul_unit hSpeed).symm
  have hT' : HasDerivAt T ((L*κ) • N s) s := by
    rw [hκL]
    change HasDerivAt T (curveVectorLength (deriv T s) • unitCurveVector (deriv T s)) s
    rw [curveVectorLength_smul_unit hCurv]
    exact (hT.differentiableAt (by norm_num)).hasDerivAt
  have hNB := hasDerivAt_frenet_of_unitFrame hT' (hN.differentiableAt (by norm_num)).hasDerivAt hTT hNN hTN
  obtain ⟨hOrth, hDet⟩ := frenetBasis_orthogonal hTT.self_of_nhds hNN.self_of_nhds hTN.self_of_nhds
  refine ⟨hOrth, hDet, hΓ, hT', ?_, ?_⟩
  · rw [hτL]
    exact hNB.1
  · rw [neg_mul, hτL]
    exact hNB.2

end

end GarrenBoozer.NearAxis
