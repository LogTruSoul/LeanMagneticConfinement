import GarrenBoozer.NearAxis.BoozerTargetNaturality
import GarrenBoozer.NearAxis.UniformTracePolynomial

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Set

noncomputable section

private def realConstantTraceCLM {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] :
    ℝ →L[ℝ] C(Θ,ℂ) := by
  let L : ℝ →ₗ[ℝ] C(Θ,ℂ) :=
    { toFun := fun r => ContinuousMap.const Θ (r : ℂ)
      map_add' := fun x y => ContinuousMap.ext (fun _ => Complex.ofReal_add x y)
      map_smul' := fun x y => ContinuousMap.ext (fun _ => by simp) }
  refine L.mkContinuous 1 (fun r => ?_)
  refine (ContinuousMap.norm_le _ (by positivity)).2 (fun θ => ?_)
  change ‖(r : ℂ)‖ ≤ 1*‖r‖
  simp

private def uniformConstantTrace {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    {δ : ℝ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f δ) : uniformTraceFunctions (X := Θ) δ := by
  let L : ℝ →L[ℝ] C(Θ,ℂ) := realConstantTraceCLM
  exact ⟨L ∘ f,L.contDiff.contDiffAt.comp δ hf⟩

@[simp] private theorem parameterTraceEvaluation_uniformConstantTrace
    {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] {δ t : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f δ) (θ : Θ) :
    parameterTraceEvaluation δ t θ (uniformConstantTrace hf) = (f t : ℂ) := rfl

/-- Finite Boozer targets over the uniform parameter trace ring.
The one-sided radial profile traces are the derivatives at the
physical normalized radial endpoint. -/
theorem uniformBoozerTargets_of_actual_traces {T : ℝ} [Fact (0 < T)]
    {s : Set ℝ} {δ₀ : ℝ} (N a : ℝ)
    (B₀ axisStrength : ℝ → ℝ) (ι I G : ℝ → ℝ → ℝ) (β b : ℝ → Vec3 ℝ → ℝ)
    (hStrength : ∀ δ ∈ s, ∀ φ, b δ (transverseSlice φ 0) = axisStrength δ)
    (hStrengthReg : ContDiffAt ℝ 2 axisStrength δ₀) (hStrength₀ : axisStrength δ₀ ≠ 0)
    (hB₀ : ContDiffAt ℝ 2 B₀ δ₀)
    (hι : ContDiffAt ℝ 2 (fun δ => ι δ 0) δ₀)
    (hG : ContDiffAt ℝ 2 (fun δ => G δ 0) δ₀)
    (h₂ : ∀ f ∈ ({ι,I,G} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 1 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0) δ₀)
    (h₄ : ∀ f ∈ ({I,G} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 2 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0/2) δ₀)
    (bp βp : DiskPolynomial (uniformTraceFunctions (X := AddCircle T) δ₀))
    (hbEq : ∀ δ ∈ s, ∀ φ : ℝ, MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : AddCircle T)) bp =
      MvPolynomial.map Complex.ofRealHom (diskTaylor (b δ ∘ transverseSlice φ) 3))
    (hβEq : ∀ δ ∈ s, ∀ φ : ℝ, MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : AddCircle T)) βp =
      MvPolynomial.map Complex.ofRealHom (diskTaylor (β δ ∘ transverseSlice φ) 2)) :
    ∃ W : DiskPolynomial (uniformTraceFunctions (X := AddCircle T) δ₀),
      ∃ R : Fin 4 → DiskPolynomial (uniformTraceFunctions (X := AddCircle T) δ₀),
        ∀ δ ∈ s, ∀ φ : ℝ,
          let f := parameterTraceEvaluation δ₀ δ (φ : AddCircle T)
          MvPolynomial.map f W = MvPolynomial.map Complex.ofRealHom (boozerPitchTaylor (ι δ) (B₀ δ) N a) ∧
          ∀ i, MvPolynomial.map f (R i) =
            MvPolynomial.map Complex.ofRealHom (boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ)
              (B₀ δ) φ a i) := by
  let U := uniformTraceFunctions (X := AddCircle T) δ₀
  let B : U := uniformConstantTrace hB₀
  let i : U := uniformConstantTrace hι
  let g : U := uniformConstantTrace hG
  let n : U := uniformConstantTrace (contDiffAt_const (c := N))
  let i₂ : U := uniformConstantTrace (h₂ ι (by simp))
  let I₂ : U := uniformConstantTrace (h₂ I (by simp))
  let G₂ : U := uniformConstantTrace (h₂ G (by simp))
  let I₄ : U := uniformConstantTrace (h₄ I (by simp))
  let G₄ : U := uniformConstantTrace (h₄ G (by simp))
  let reciproc : U := uniformConstantTrace (hStrengthReg.inv hStrength₀)
  let W : DiskPolynomial U := C (i-n)+C i₂*(uPoly^2+vPoly^2)
  let R := boozerTargetsFromRadialCoefficients B i i₂ I₂ I₄ g G₂ G₄ reciproc βp bp
  refine ⟨W,R,?_⟩
  intro δ hδ φ f
  constructor
  · have hr :
      iteratedDerivWithin 1 (fun q => ι δ (B₀ δ*q/2)-N) (Icc 0 a) 0 =
        iteratedDerivWithin 1 (fun q => ι δ (B₀ δ*q/2)) (Icc 0 a) 0 := by
      simp [iteratedDerivWithin_one,derivWithin_sub_const]
    simp [W, i, n, i₂, boozerPitchTaylor, hr, radiusSquaredPolynomial, uPoly,vPoly,f]
  · intro j
    rw [show R j = boozerTargetsFromRadialCoefficients B i i₂ I₂ I₄ g G₂ G₄ reciproc βp bp j from rfl,
      map_boozerTargetsFromRadialCoefficients]
    rw [show f = parameterTraceEvaluation δ₀ δ (φ : AddCircle T) from rfl, hbEq δ hδ φ, hβEq δ hδ φ]
    rw [← boozerTargetsFromRadialCoefficients_actual (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) φ a,
      map_boozerTargetsFromRadialCoefficients]
    simp [B,i,i₂,I₂,I₄,g,G₂,G₄,reciproc,hStrength δ hδ φ, Function.comp_def]

end

end GarrenBoozer.NearAxis
