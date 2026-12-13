import GarrenBoozer.NearAxis.ToroidalAxisTraces
import GarrenBoozer.NearAxis.FrenetInvariants
import GarrenBoozer.Foundations.CompactTraceChain

namespace GarrenBoozer.NearAxis

open Geometry Matrix Set

noncomputable section

private theorem contDiffAt_vecDot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Vec3 ℝ} {x : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => f y ⬝ᵥ g y) x := by
  unfold dotProduct
  exact ContDiffAt.sum (fun i _ => ((contDiffAt_pi.mp hf) i).mul ((contDiffAt_pi.mp hg) i))

private theorem contDiffAt_vecCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Vec3 ℝ} {x : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => f y ⨯₃ g y) x := by
  apply contDiffAt_pi.mpr
  intro i
  have hf' := contDiffAt_pi.mp hf
  have hg' := contDiffAt_pi.mp hg
  fin_cases i
  · change ContDiffAt ℝ n (fun y => f y 1*g y 2 - f y 2*g y 1) x
    exact ((hf' 1).mul (hg' 2)).sub ((hf' 2).mul (hg' 1))
  · change ContDiffAt ℝ n (fun y => f y 2*g y 0 - f y 0*g y 2) x
    exact ((hf' 2).mul (hg' 0)).sub ((hf' 0).mul (hg' 2))
  · change ContDiffAt ℝ n (fun y => f y 0*g y 1 - f y 1*g y 0) x
    exact ((hf' 0).mul (hg' 1)).sub ((hf' 1).mul (hg' 0))

private def invariantsFromAxisDerivatives (y : Vec3 ℝ × Vec3 ℝ × Vec3 ℝ) : ℝ × ℝ × ℝ :=
  (curveVectorLength y.1, curvatureOfDerivatives y.1 y.2.1,
    torsionOfDerivatives y.1 y.2.1 y.2.2)

private theorem contDiffAt_invariantsFromAxisDerivatives {y : Vec3 ℝ × Vec3 ℝ × Vec3 ℝ}
    {n : WithTop ℕ∞} (hV : 0 < y.1 ⬝ᵥ y.1)
    (hC : 0 < (y.1 ⨯₃ y.2.1) ⬝ᵥ (y.1 ⨯₃ y.2.1)) :
    ContDiffAt ℝ n invariantsFromAxisDerivatives y := by
  let A : Vec3 ℝ × Vec3 ℝ × Vec3 ℝ → Vec3 ℝ := fun z => z.2.1
  let J : Vec3 ℝ × Vec3 ℝ × Vec3 ℝ → Vec3 ℝ := fun z => z.2.2
  have hV' : ContDiffAt ℝ n (fun z : Vec3 ℝ × Vec3 ℝ × Vec3 ℝ => z.1) y := contDiffAt_fst
  have hA' : ContDiffAt ℝ n A y := contDiffAt_snd.fst
  have hJ' : ContDiffAt ℝ n J y := contDiffAt_snd.snd
  have hC' := contDiffAt_vecCross hV' hA'
  have hVnorm := (contDiffAt_vecDot hV' hV').sqrt hV.ne'
  have hCnormSq := contDiffAt_vecDot hC' hC'
  have hCnorm := hCnormSq.sqrt hC.ne'
  have hκ := hCnorm.div (hVnorm.pow 3) (pow_ne_zero 3 (Real.sqrt_pos.2 hV).ne')
  have hτ := (contDiffAt_vecDot hC' hJ').div hCnormSq hC.ne'
  exact hVnorm.prodMk (hκ.prodMk hτ)

/-- The physical axis speed, curvature and torsion retain two parameter
derivatives in the uniform norm. The construction uses the original
spatial derivatives through order three and a nonsingular Frenet frame. -/
theorem axisInvariantTrace_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {n : ℕ} {X : ℝ → Vec3 ℝ → Vec3 ℝ}
    (hs : IsOpen s) (h : CompactSpatialDerivativeTraces K s n X) (hn : 3 ≤ n)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ 3 (X δ) (transverseSlice t 0))
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => X δ (T • basisPhi + z)) =ᶠ[nhds (transverseSlice t 0)] X δ)
    (hSpeed : ∀ δ ∈ s, ∀ t, 0 <
      deriv (diskAxisCurve (X δ)) t ⬝ᵥ deriv (diskAxisCurve (X δ)) t)
    (hCurv : ∀ δ ∈ s, ∀ t, 0 < deriv (curveAxisTangent (diskAxisCurve (X δ))) t ⬝ᵥ
      deriv (curveAxisTangent (diskAxisCurve (X δ))) t) :
    ∃ S : ℝ → C(AddCircle T,ℝ × ℝ × ℝ), ContDiffOn ℝ 2 S s ∧
      ∀ δ ∈ s, ∀ t : ℝ,
        S δ (t : AddCircle T) = (curveAxisSpeed (diskAxisCurve (X δ)) t,
          curveAxisCurvature (diskAxisCurve (X δ)) t,
          curveAxisTorsion (diskAxisCurve (X δ)) t) := by
  obtain ⟨V,hV,hVeq⟩ := toroidalAxisDerivativeTrace_of_compactFamily h 1
    ((by norm_num : 1 ≤ 3).trans hn) hK
    (fun δ hδ t => (hSlice δ hδ t).of_le (by norm_num)) hPer
  obtain ⟨A,hA,hAeq⟩ := toroidalAxisDerivativeTrace_of_compactFamily h 2
    ((by norm_num : 2 ≤ 3).trans hn) hK
    (fun δ hδ t => (hSlice δ hδ t).of_le (by norm_num)) hPer
  obtain ⟨J,hJ,hJeq⟩ := toroidalAxisDerivativeTrace_of_compactFamily h 3 hn hK hSlice hPer
  let F : ℝ → C(AddCircle T,Vec3 ℝ × Vec3 ℝ × Vec3 ℝ) :=
    fun δ => (V δ).prodMk ((A δ).prodMk (J δ))
  have hF : ContDiffOn ℝ 2 F s :=
    ContDiffOn.compactTrace_prodMk hV (ContDiffOn.compactTrace_prodMk hA hJ)
  have hAxis (δ : ℝ) (hδ : δ ∈ s) (t : ℝ) :
      ContDiffAt ℝ 3 (diskAxisCurve (X δ)) t := contDiffAt_diskAxisCurve (hSlice δ hδ t)
  have hFeq (δ : ℝ) (hδ : δ ∈ s) (t : ℝ) :
      F δ (t : AddCircle T) = (deriv (diskAxisCurve (X δ)) t,
        deriv (deriv (diskAxisCurve (X δ))) t,
        deriv (deriv (deriv (diskAxisCurve (X δ)))) t) := by
    let γ := diskAxisCurve (X δ)
    have h₂ : iteratedDeriv 2 γ = deriv (deriv γ) := by
      change iteratedDeriv (1+1) γ = _
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h₃ : iteratedDeriv 3 γ = deriv (deriv (deriv γ)) := by
      change iteratedDeriv (2+1) γ = _
      rw [iteratedDeriv_succ, h₂]
    simp only [F, ContinuousMap.prod_eval, hVeq δ hδ, hAeq δ hδ, hJeq δ hδ,
      iteratedDeriv_one, show iteratedDeriv 2 (diskAxisCurve (X δ)) = _ from h₂,
      show iteratedDeriv 3 (diskAxisCurve (X δ)) = _ from h₃]
    rfl
  have hG (δ : ℝ) (hδ : δ ∈ s) (θ : AddCircle T) :
      ContDiffAt ℝ (2 : ℕ) invariantsFromAxisDerivatives (F δ θ) := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
    change ContDiffAt ℝ (2 : ℕ) invariantsFromAxisDerivatives (F δ (t : AddCircle T))
    rw [hFeq δ hδ t]
    exact contDiffAt_invariantsFromAxisDerivatives (hSpeed δ hδ t)
      (crossVelocity_acceleration_positive (hAxis δ hδ t) (hSpeed δ hδ t) (hCurv δ hδ t))
  obtain ⟨S,hS,hSeq⟩ := exists_contDiffOn_compactTrace_chain hs _ hF hG
  refine ⟨S, hS, ?_⟩
  intro δ hδ t
  rw [hSeq δ hδ, hFeq δ hδ t]
  change (_, curvatureOfDerivatives _ _, torsionOfDerivatives _ _ _) = _
  rw [← curveAxisCurvature_eq_of_derivatives (hAxis δ hδ t) (hSpeed δ hδ t) (hCurv δ hδ t),
    ← curveAxisTorsion_eq_of_derivatives (hAxis δ hδ t) (hSpeed δ hδ t) (hCurv δ hδ t)]
  rfl

private def frameFromAxisDerivatives (q : Vec3 ℝ × Vec3 ℝ) : Fin 3 → Vec3 ℝ :=
  let tangent := unitCurveVector q.1
  let binormal := unitCurveVector (q.1 ⨯₃ q.2)
  ![binormal ⨯₃ tangent, binormal, tangent]

private theorem contDiffAt_frameFromAxisDerivatives {q : Vec3 ℝ × Vec3 ℝ} {n : WithTop ℕ∞}
    (hV : 0 < q.1 ⬝ᵥ q.1) (hC : 0 < (q.1 ⨯₃ q.2) ⬝ᵥ (q.1 ⨯₃ q.2)) :
    ContDiffAt ℝ n frameFromAxisDerivatives q := by
  have hV' : ContDiffAt ℝ n (Prod.fst : Vec3 ℝ × Vec3 ℝ → Vec3 ℝ) q := contDiffAt_fst
  have hA' : ContDiffAt ℝ n (Prod.snd : Vec3 ℝ × Vec3 ℝ → Vec3 ℝ) q := contDiffAt_snd
  have hT := contDiffAt_unitCurveVector hV' hV
  have hB := contDiffAt_unitCurveVector (contDiffAt_vecCross hV' hA') hC
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_vecCross hB hT
  · exact hB
  · exact hT

private theorem frameFromAxisDerivatives_eq {γ : ℝ → Vec3 ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s)
    (hSpeed : 0 < deriv γ s ⬝ᵥ deriv γ s)
    (hCurv : 0 < deriv (curveAxisTangent γ) s ⬝ᵥ deriv (curveAxisTangent γ) s) :
    frameFromAxisDerivatives (deriv γ s, deriv (deriv γ) s) =
      ![curveAxisNormal γ s, curveAxisBinormal γ s, curveAxisTangent γ s] := by
  let L := curveAxisSpeed γ s
  let ν := curveVectorLength (deriv (curveAxisTangent γ) s)
  let B := curveAxisBinormal γ s
  let N := curveAxisNormal γ s
  let T := curveAxisTangent γ s
  have hL : 0 < L := Real.sqrt_pos.2 hSpeed
  have hν : 0 < ν := Real.sqrt_pos.2 hCurv
  have hOrth := (curveAxisFrenet_of_contDiff s hγ hSpeed hCurv).1
  have hB : B ⬝ᵥ B = 1 := by
    have h := congrFun (congrFun hOrth (1 : Fin 3)) (1 : Fin 3)
    simpa [B, frenetBasisColumns, Matrix.mul_apply, dotProduct, Function.swap] using h
  have hT : T ⬝ᵥ T = 1 := by
    have h := congrFun (congrFun hOrth (2 : Fin 3)) (2 : Fin 3)
    simpa [T, frenetBasisColumns, Matrix.mul_apply, dotProduct, Function.swap] using h
  have hNT : N ⬝ᵥ T = 0 := by
    have h := congrFun (congrFun hOrth (0 : Fin 3)) (2 : Fin 3)
    simpa [N, T, frenetBasisColumns, Matrix.mul_apply, dotProduct, Function.swap] using h
  have hNorm : unitCurveVector (deriv γ s ⨯₃ deriv (deriv γ) s) = B := by
    have hCross : deriv γ s ⨯₃ deriv (deriv γ) s = (L^2*ν) • B :=
      crossVelocity_acceleration hγ hSpeed hCurv
    rw [hCross, unitCurveVector]
    have hLen : curveVectorLength ((L^2*ν) • B) = L^2*ν := by
      rw [curveVectorLength, dotProduct_smul, smul_dotProduct, hB, smul_eq_mul, smul_eq_mul,
        mul_one, ← pow_two, Real.sqrt_sq (by positivity : 0 ≤ L^2*ν)]
    rw [hLen, smul_smul, inv_mul_cancel₀ (by positivity : L^2*ν ≠ 0), one_smul]
  have hNormal : B ⨯₃ T = N := by
    change T ⨯₃ N ⨯₃ T = N
    rw [cross_cross_eq_smul_sub_smul, hT, hNT, one_smul, zero_smul, sub_zero]
  change ![unitCurveVector (deriv γ s ⨯₃ deriv (deriv γ) s) ⨯₃ T,
    unitCurveVector (deriv γ s ⨯₃ deriv (deriv γ) s), T] = ![N,B,T]
  rw [hNorm, hNormal]

/-- The actual Frenet frame inherits both parameter derivatives in
the uniform angular norm from the original chart's derivative traces. -/
theorem axisFrameTrace_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {n : ℕ} {X : ℝ → Vec3 ℝ → Vec3 ℝ}
    (hs : IsOpen s) (h : CompactSpatialDerivativeTraces K s n X) (hn : 2 ≤ n)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ 3 (X δ) (transverseSlice t 0))
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => X δ (T • basisPhi + z)) =ᶠ[nhds (transverseSlice t 0)] X δ)
    (hSpeed : ∀ δ ∈ s, ∀ t, 0 <
      deriv (diskAxisCurve (X δ)) t ⬝ᵥ deriv (diskAxisCurve (X δ)) t)
    (hCurv : ∀ δ ∈ s, ∀ t, 0 < deriv (curveAxisTangent (diskAxisCurve (X δ))) t ⬝ᵥ
      deriv (curveAxisTangent (diskAxisCurve (X δ))) t) :
    ∃ S : ℝ → C(AddCircle T,Fin 3 → Vec3 ℝ), ContDiffOn ℝ 2 S s ∧
      ∀ δ ∈ s, ∀ t : ℝ,
        S δ (t : AddCircle T) = ![curveAxisNormal (diskAxisCurve (X δ)) t,
          curveAxisBinormal (diskAxisCurve (X δ)) t, curveAxisTangent (diskAxisCurve (X δ)) t] := by
  obtain ⟨V,hV,hVeq⟩ := toroidalAxisDerivativeTrace_of_compactFamily h 1
    ((by norm_num : 1 ≤ 2).trans hn) hK
    (fun δ hδ t => (hSlice δ hδ t).of_le (by norm_num)) hPer
  obtain ⟨A,hA,hAeq⟩ := toroidalAxisDerivativeTrace_of_compactFamily h 2 hn hK
    (fun δ hδ t => (hSlice δ hδ t).of_le (by norm_num)) hPer
  let F := fun δ => (V δ).prodMk (A δ)
  have hF : ContDiffOn ℝ 2 F s := ContDiffOn.compactTrace_prodMk hV hA
  have hFeq (δ : ℝ) (hδ : δ ∈ s) (t : ℝ) :
      F δ (t : AddCircle T) = (deriv (diskAxisCurve (X δ)) t,
        deriv (deriv (diskAxisCurve (X δ))) t) := by
    have h₂ : iteratedDeriv 2 (diskAxisCurve (X δ)) = deriv (deriv (diskAxisCurve (X δ))) := by
      change iteratedDeriv (1+1) (diskAxisCurve (X δ)) = _
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp only [F, ContinuousMap.prod_eval, hVeq δ hδ, hAeq δ hδ, iteratedDeriv_one, h₂]
  have hG (δ : ℝ) (hδ : δ ∈ s) (θ : AddCircle T) :
      ContDiffAt ℝ (2 : ℕ) frameFromAxisDerivatives (F δ θ) := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
    change ContDiffAt ℝ (2 : ℕ) frameFromAxisDerivatives (F δ (t : AddCircle T))
    rw [hFeq δ hδ t]
    exact contDiffAt_frameFromAxisDerivatives (hSpeed δ hδ t)
      (crossVelocity_acceleration_positive (contDiffAt_diskAxisCurve (hSlice δ hδ t))
        (hSpeed δ hδ t) (hCurv δ hδ t))
  obtain ⟨S,hS,hSeq⟩ := exists_contDiffOn_compactTrace_chain hs _ hF hG
  refine ⟨S, hS, ?_⟩
  intro δ hδ t
  rw [hSeq δ hδ, hFeq δ hδ t]
  exact frameFromAxisDerivatives_eq (contDiffAt_diskAxisCurve (hSlice δ hδ t))
    (hSpeed δ hδ t) (hCurv δ hδ t)

end

end GarrenBoozer.NearAxis
