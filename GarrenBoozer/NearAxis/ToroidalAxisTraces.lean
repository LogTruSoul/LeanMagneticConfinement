import GarrenBoozer.NearAxis.AxisDerivativeTraces
import GarrenBoozer.NearAxis.AxisChartJets
import GarrenBoozer.Foundations.CompactSpatialVariations
import GarrenBoozer.Foundations.LinearJets

namespace GarrenBoozer.NearAxis

open Filter Set Geometry
open scoped Topology

noncomputable section

theorem contDiffAt_diskAxisCurve {chart : Vec3 ℝ → Vec3 ℝ} {k : WithTop ℕ∞} {t : ℝ}
    (h : ContDiffAt ℝ k chart (transverseSlice t 0)) :
    ContDiffAt ℝ k (diskAxisCurve chart) t := by
  let L : ℝ →L[ℝ] Vec3 ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight basisPhi
  have hL (u : ℝ) : L u = transverseSlice u 0 := by
    change u • basisPhi = transverseInclusion 0 + u • basisPhi
    simp
  have h₀ : ContDiffAt ℝ k chart (L t) := (hL t).symm ▸ h
  have he : diskAxisCurve chart = chart ∘ L := funext (fun u => congrArg chart (hL u).symm)
  rw [he]
  exact h₀.comp t L.contDiff.contDiffAt

/-- The ordinary toroidal derivatives of the actual axis are the spatial
Fréchet derivatives of the chart evaluated repeatedly on its toroidal
coordinate direction. This identity uses the available finite order. -/
theorem iteratedDeriv_diskAxisCurve {chart : Vec3 ℝ → Vec3 ℝ} (k : ℕ) (t : ℝ)
    (h : ContDiffAt ℝ k chart (transverseSlice t 0)) :
    iteratedDeriv k (diskAxisCurve chart) t =
      iteratedFDeriv ℝ k chart (transverseSlice t 0) (fun _ => basisPhi) := by
  let L : ℝ →L[ℝ] Vec3 ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight basisPhi
  have hL (u : ℝ) : L u = transverseSlice u 0 := by
    change u • basisPhi = transverseInclusion 0 + u • basisPhi
    simp
  have h₀ : ContDiffAt ℝ k chart (L t) := (hL t).symm ▸ h
  have hD := iteratedFDeriv_comp_linear_at L k h₀
  have hEval := congrArg (fun f : ℝ [×k]→L[ℝ] Vec3 ℝ => f fun _ => 1) hD
  have he : diskAxisCurve chart = chart ∘ L := funext (fun u => congrArg chart (hL u).symm)
  rw [he]
  simpa only [iteratedDeriv_eq_iteratedFDeriv, ← hL, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    Function.comp_apply, show L 1 = basisPhi by simp [L]] using hEval

/-- The toroidal derivatives of the axis inherit the same two parameter
derivatives in the uniform norm, from the actual spatial trace tower. -/
theorem toroidalAxisDerivativeTrace_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {n : ℕ} {X : ℝ → Vec3 ℝ → Vec3 ℝ}
    (h : CompactSpatialDerivativeTraces K s n X) (k : ℕ) (hk : k ≤ n)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ k (X δ) (transverseSlice t 0))
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => X δ (T • basisPhi + z)) =ᶠ[𝓝 (transverseSlice t 0)] X δ) :
    ∃ A : ℝ → C(AddCircle T,Vec3 ℝ), ContDiffOn ℝ 2 A s ∧
      ∀ δ ∈ s, ∀ t : ℝ, A δ (t : AddCircle T) = iteratedDeriv k (diskAxisCurve (X δ)) t := by
  obtain ⟨A,hA,hEq⟩ := axisDerivativeTrace_of_compactSpatialFamily h k hk hK hPer
  let L : (Vec3 ℝ [×k]→L[ℝ] Vec3 ℝ) →L[ℝ] Vec3 ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec3 ℝ) (Vec3 ℝ) (fun _ => basisPhi)
  let E := compactTracePostcompose (K := AddCircle T) L
  refine ⟨E ∘ A, E.contDiff.comp_contDiffOn hA, ?_⟩
  intro δ hδ t
  change compactTracePostcompose L (A δ) (t : AddCircle T) = _
  rw [compactTracePostcompose_apply, hEq δ hδ, iteratedDeriv_diskAxisCurve k t (hSlice δ hδ t)]
  rfl

end

end GarrenBoozer.NearAxis
