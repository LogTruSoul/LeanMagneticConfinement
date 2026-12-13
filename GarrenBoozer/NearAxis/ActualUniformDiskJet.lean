import GarrenBoozer.NearAxis.ActualDiskCoefficientTraces
import GarrenBoozer.NearAxis.UniformTracePolynomial

namespace GarrenBoozer.NearAxis

open Geometry Set

set_option synthInstance.maxHeartbeats 60000 in
/-- A genuine family of physical Frenet offsets supplies a single
disk jet over the uniform parameter trace ring. All its evaluations
recover the original Taylor polynomials of the same chart. -/
theorem actualUniformDiskJet_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {n : ℕ} {X : ℝ → Vec3 ℝ → Vec3 ℝ}
    {δ₀ : ℝ} (hs : IsOpen s) (hδ₀ : δ₀ ∈ s)
    (h : CompactSpatialDerivativeTraces K s n X) (hn : 4 ≤ n)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => X δ (T • basisPhi + z)) =ᶠ[nhds (transverseSlice t 0)] X δ)
    (hSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ 4 (X δ) (transverseSlice t 0))
    (hSpeed : ∀ δ ∈ s, ∀ t, 0 <
      deriv (diskAxisCurve (X δ)) t ⬝ᵥ deriv (diskAxisCurve (X δ)) t)
    (hCurv : ∀ δ ∈ s, ∀ t, 0 < deriv (curveAxisTangent (diskAxisCurve (X δ))) t ⬝ᵥ
      deriv (curveAxisTangent (diskAxisCurve (X δ))) t) :
    let γ δ := diskAxisCurve (X δ)
    let frame δ φ := ![curveAxisNormal (γ δ) φ,curveAxisBinormal (γ δ) φ,curveAxisTangent (γ δ) φ]
    let q δ φ := actualDiskJetData (physicalFrameOffsets (X δ) (γ δ) (frame δ)) φ
    ∃ Q : DiskJetData (uniformTraceFunctions (X := AddCircle T) δ₀),
      (∀ i, (Q.shape i).totalDegree ≤ 4 ∧ (Q.toroidal i).totalDegree ≤ 3) ∧
      ∀ δ ∈ s, ∀ φ : ℝ,
        Q.map (parameterTraceEvaluation δ₀ δ (φ : AddCircle T)) =
          (q δ φ).map Complex.ofRealHom := by
  intro γ frame q
  have hTraces := actualDiskCoefficientTraces_of_compactFamily hs h hn hK hPer hSlice hSpeed hCurv
  have hShape (i : Fin 3) := exists_uniformTracePolynomial_of_circle_coefficients hs hδ₀ 4
    (fun δ φ => (q δ φ).shape i)
    (fun δ _ φ => diskTaylor_totalDegree
      (meridionalOffsets (physicalFrameOffsets (X δ) (γ δ) (frame δ)) φ i) 4)
    (fun a _ => (hTraces i a).1)
  have hTor (i : Fin 3) := exists_uniformTracePolynomial_of_circle_coefficients hs hδ₀ 3
    (fun δ φ => (q δ φ).toroidal i)
    (fun δ _ φ => diskTaylor_totalDegree
      (meridionalOffsetsToroidal (physicalFrameOffsets (X δ) (γ δ) (frame δ)) φ i) 3)
    (fun a _ => (hTraces i a).2)
  classical
  let Q : DiskJetData (uniformTraceFunctions (X := AddCircle T) δ₀) :=
    ⟨fun i => (hShape i).choose, fun i => (hTor i).choose⟩
  refine ⟨Q,fun i => ⟨(hShape i).choose_spec.1,(hTor i).choose_spec.1⟩,?_⟩
  intro δ hδ φ
  exact congrArg₂ DiskJetData.mk
    (funext (fun i => (hShape i).choose_spec.2 δ hδ φ))
    (funext (fun i => (hTor i).choose_spec.2 δ hδ φ))

end GarrenBoozer.NearAxis
