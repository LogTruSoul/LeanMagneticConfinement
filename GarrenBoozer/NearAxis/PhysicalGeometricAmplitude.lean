import GarrenBoozer.NearAxis.ActualUniformDiskJet
import GarrenBoozer.NearAxis.UniformBoozerTargets
import GarrenBoozer.NearAxis.ScalarDiskCoefficientTraces
import GarrenBoozer.NearAxis.GeometricAmplitudeOfRealRows

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Set Matrix
open scoped Topology

set_option synthInstance.maxHeartbeats 60000 in
/-- The four physical geometric rows of an actual Boozer family hold
in the angular two-amplitude ring. The output retains the actual
chart, frame and profile evaluations throughout the parameter region. -/
theorem physicalGeometricAmplitude_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {δ₀ : ℝ} (hs : IsOpen s) (hδ₀ : δ₀ ∈ s)
    {X B : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ strength₀ : ℝ → ℝ} {N a : ℝ}
    (ha : 0 < a) (hB₀pos : ∀ δ ∈ s, 0 < B₀ δ)
    (hX : CompactSpatialDerivativeTraces K s 4 X)
    (hb : CompactSpatialDerivativeTraces K s 4 b)
    (hβ : CompactSpatialDerivativeTraces K s 2 β)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hXPer : ∀ δ ∈ s, ∀ t : ℝ, (fun z => X δ (T • basisPhi + z)) =ᶠ[nhds (transverseSlice t 0)] X δ)
    (hbPer : ∀ δ ∈ s, ∀ t : ℝ, (fun z => b δ (T • basisPhi + z)) =ᶠ[nhds (transverseSlice t 0)] b δ)
    (hβPer : ∀ δ ∈ s, ∀ t : ℝ, (fun z => β δ (T • basisPhi + z)) =ᶠ[nhds (transverseSlice t 0)] β δ)
    (hXSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ 4 (X δ) (transverseSlice t 0))
    (hbSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ 3 (b δ) (transverseSlice t 0))
    (hβSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ 2 (β δ) (transverseSlice t 0))
    (hInv : ∀ δ ∈ s, ∀ t, (fderiv ℝ (X δ) (transverseSlice t 0)).IsInvertible)
    (hCurv : ∀ δ ∈ s, ∀ t, 0 < deriv (curveAxisTangent (diskAxisCurve (X δ))) t ⬝ᵥ
      deriv (curveAxisTangent (diskAxisCurve (X δ))) t)
    (hB : ∀ δ ∈ s, ∀ t, ContinuousAt (B δ) (X δ (transverseSlice t 0)))
    (hAxisStrength : ∀ δ ∈ s, ∀ t, b δ (transverseSlice t 0) = strength₀ δ)
    (hAxisNonzero : ∀ δ ∈ s, strength₀ δ ≠ 0)
    (hAxisReg : ContDiffAt ℝ 2 strength₀ δ₀) (hB₀ : ContDiffAt ℝ 2 B₀ δ₀)
    (hι₀ : ContDiffAt ℝ 2 (fun δ => ι δ 0) δ₀) (hG₀ : ContDiffAt ℝ 2 (fun δ => G δ 0) δ₀)
    (h₂ : ∀ f ∈ ({ι,I,G} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 1 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0) δ₀)
    (h₄ : ∀ f ∈ ({I,G} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 2 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0/2) δ₀)
    (hι : ∀ δ ∈ s, ContDiffOn ℝ 1 (ι δ) (Icc 0 (B₀ δ*a/2)))
    (hI : ∀ δ ∈ s, ContDiffOn ℝ 2 (I δ) (Icc 0 (B₀ δ*a/2)))
    (hG : ∀ δ ∈ s, ContDiffOn ℝ 2 (G δ) (Icc 0 (B₀ δ*a/2)))
    (hTube : ∀ δ ∈ s, ∀ φ : ℝ, ∀ w : Transverse, w ≠ 0 →
      ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), ∃ χ rad,
        BoozerEquilibriumAt (B δ) (X δ) (p δ) (b δ) (β δ) χ rad (ι δ) (I δ) (G δ) (P δ)
          (transverseSlice φ (r • w)) (B₀ δ) N) :
    let U := uniformTraceFunctions (X := AddCircle T) δ₀
    let γ δ := diskAxisCurve (X δ)
    let frame δ φ := ![curveAxisNormal (γ δ) φ,curveAxisBinormal (γ δ) φ,curveAxisTangent (γ δ) φ]
    let q δ φ := actualDiskJetData (physicalFrameOffsets (X δ) (γ δ) (frame δ)) φ
    ∃ (Q : DiskJetData U) (L κ τ : U) (W : DiskPolynomial U) (R : Fin 4 → DiskPolynomial U),
      (∀ δ ∈ s, ∀ φ : ℝ,
        let f := parameterTraceEvaluation δ₀ δ (φ : AddCircle T)
        Q.map f = (q δ φ).map Complex.ofRealHom ∧
        f L = (curveAxisSpeed (γ δ) φ : ℂ) ∧ f κ = (curveAxisCurvature (γ δ) φ : ℂ) ∧
        f τ = (curveAxisTorsion (γ δ) φ : ℂ) ∧
        MvPolynomial.map f W = MvPolynomial.map Complex.ofRealHom (boozerPitchTaylor (ι δ) (B₀ δ) N a) ∧
        ∀ j, MvPolynomial.map f (R j) =
          MvPolynomial.map Complex.ofRealHom (boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ)
            (B₀ δ) φ a j)) ∧
      (let f := uniformParameterAmplitudeHom (X := AddCircle T) δ₀
       let v := Q.map f
       JetEq 2 (v.rawJacobian (f L) (f κ) (f τ) (MvPolynomial.map f (R 0))) 0 ∧
       JetEq 3 (v.rawMetric (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 1))) 0 ∧
       JetEq 3 (v.rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 2)) 0) 0 ∧
       JetEq 3 (v.rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 3)) 1) 0) := by
  intro U γ frame q
  have hSpeed (δ : ℝ) (hδ : δ ∈ s) (φ : ℝ) :
      0 < deriv (γ δ) φ ⬝ᵥ deriv (γ δ) φ :=
    diskAxisCurve_positiveSpeed ((hXSlice δ hδ φ).differentiableAt (by norm_num)) (hInv δ hδ φ)
  obtain ⟨Q,_,hQ⟩ := actualUniformDiskJet_of_compactFamily hs hδ₀ hX le_rfl hK hXPer hXSlice hSpeed hCurv
  obtain ⟨Z,hZ,hZeq⟩ := axisInvariantTrace_of_compactFamily hs hX (by decide : 3 ≤ 4) hK
    (fun δ hδ φ => (hXSlice δ hδ φ).of_le (by norm_num)) hXPer hSpeed hCurv
  let fst := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let snd := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let L₁ := compactTracePostcompose (K := AddCircle T) (Complex.ofRealCLM.comp fst)
  let L₂ := compactTracePostcompose (K := AddCircle T)
    (Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp snd))
  let L₃ := compactTracePostcompose (K := AddCircle T)
    (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp snd))
  have hZ₀ := hZ.contDiffAt (hs.mem_nhds hδ₀)
  let L : U := ⟨L₁ ∘ Z,L₁.contDiff.contDiffAt.comp δ₀ hZ₀⟩
  let κ : U := ⟨L₂ ∘ Z,L₂.contDiff.contDiffAt.comp δ₀ hZ₀⟩
  let τ : U := ⟨L₃ ∘ Z,L₃.contDiff.contDiffAt.comp δ₀ hZ₀⟩
  obtain ⟨bp,_,hbp⟩ := exists_uniformTracePolynomial_of_circle_coefficients hs hδ₀ 3
    (fun δ φ => diskTaylor (b δ ∘ transverseSlice φ) 3)
    (fun δ _ φ => diskTaylor_totalDegree (b δ ∘ transverseSlice φ) 3)
    (fun j _ => scalarDiskCoefficientTraces_of_compactFamily hb 3 (by decide : 3 ≤ 4) hK hbPer hbSlice j)
  obtain ⟨βp,_,hβp⟩ := exists_uniformTracePolynomial_of_circle_coefficients hs hδ₀ 2
    (fun δ φ => diskTaylor (β δ ∘ transverseSlice φ) 2)
    (fun δ _ φ => diskTaylor_totalDegree (β δ ∘ transverseSlice φ) 2)
    (fun j _ => scalarDiskCoefficientTraces_of_compactFamily hβ 2 le_rfl hK hβPer hβSlice j)
  obtain ⟨W,R,hWR⟩ := uniformBoozerTargets_of_actual_traces N a B₀ strength₀ ι I G β b hAxisStrength
    hAxisReg (hAxisNonzero δ₀ hδ₀) hB₀ hι₀ hG₀ h₂ h₄ bp βp hbp hβp
  refine ⟨Q,L,κ,τ,W,R,?_⟩
  have hEval (δ : ℝ) (hδ : δ ∈ s) (φ : ℝ) :
      let f := parameterTraceEvaluation δ₀ δ (φ : AddCircle T)
      Q.map f = (q δ φ).map Complex.ofRealHom ∧
      f L = (curveAxisSpeed (γ δ) φ : ℂ) ∧ f κ = (curveAxisCurvature (γ δ) φ : ℂ) ∧
      f τ = (curveAxisTorsion (γ δ) φ : ℂ) ∧
      MvPolynomial.map f W = MvPolynomial.map Complex.ofRealHom (boozerPitchTaylor (ι δ) (B₀ δ) N a) ∧
      ∀ j, MvPolynomial.map f (R j) =
        MvPolynomial.map Complex.ofRealHom (boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ)
          (B₀ δ) φ a j) := by
    refine ⟨hQ δ hδ φ,?_,?_,?_,(hWR δ hδ φ).1,(hWR δ hδ φ).2⟩
    · change L₁ (Z δ) (φ : AddCircle T) = _
      dsimp only [L₁]
      rw [compactTracePostcompose_apply,hZeq δ hδ φ]
      rfl
    · change L₂ (Z δ) (φ : AddCircle T) = _
      dsimp only [L₂]
      rw [compactTracePostcompose_apply,hZeq δ hδ φ]
      rfl
    · change L₃ (Z δ) (φ : AddCircle T) = _
      dsimp only [L₃]
      rw [compactTracePostcompose_apply,hZeq δ hδ φ]
      rfl
  refine ⟨hEval,?_⟩
  apply uniformAmplitude_geometricRows_of_realEvaluations hs hδ₀ Q L κ τ W R q
    (fun δ φ => curveAxisSpeed (γ δ) φ) (fun δ φ => curveAxisCurvature (γ δ) φ)
    (fun δ φ => curveAxisTorsion (γ δ) φ)
    (fun δ _ => boozerPitchTaylor (ι δ) (B₀ δ) N a)
    (fun δ φ => boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) φ a) hEval
  intro δ hδ φ
  exact physicalBoozer_geometricJets_of_axisChart (B₀ δ) N φ a (hB₀pos δ hδ) ha
    (hι δ hδ) (hI δ hδ) (hG δ hδ) (hB δ hδ φ)
    (hAxisStrength δ hδ φ ▸ hAxisNonzero δ hδ) (hβSlice δ hδ φ) (hbSlice δ hδ φ)
    (hXSlice δ hδ) (hInv δ hδ) (hCurv δ hδ) (hTube δ hδ φ)

end GarrenBoozer.NearAxis
