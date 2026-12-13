import GarrenBoozer.NearAxis.AxisDerivativeTraces
import GarrenBoozer.NearAxis.FrenetOffsetDerivatives
import GarrenBoozer.NearAxis.DiskTaylorTraces

namespace GarrenBoozer.NearAxis

open Geometry Set

/-- Any actual scalar field on the Boozer disk supplies Taylor
coefficient traces with the same parameter regularity. This applies
to the strength and the radial covariant coefficient. -/
theorem scalarDiskCoefficientTraces_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {n : ℕ} {f : ℝ → Vec3 ℝ → ℝ}
    (h : CompactSpatialDerivativeTraces K s n f) (j : ℕ) (hj : j ≤ n)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => f δ (T • basisPhi + z)) =ᶠ[nhds (transverseSlice t 0)] f δ)
    (hSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ j (f δ) (transverseSlice t 0))
    (a : Fin 2 →₀ ℕ) :
    ∃ A : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 A s ∧
      ∀ δ ∈ s, ∀ t : ℝ, A δ (t : AddCircle T) = (diskTaylor (f δ ∘ transverseSlice t) j).coeff a := by
  apply diskTaylorCoefficientTrace_of_derivativeTraces
  intro k hk v
  obtain ⟨D,hD,hDeq⟩ := axisDerivativeTrace_of_compactSpatialFamily h k (hk.trans hj) hK hPer
  let E : (Vec3 ℝ [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec3 ℝ) ℝ
      (fun i => transverseInclusion (Pi.single (v i) 1))
  let L := compactTracePostcompose (K := AddCircle T) E
  refine ⟨L ∘ D, L.contDiff.comp_contDiffOn hD,?_⟩
  intro δ hδ t
  change compactTracePostcompose E (D δ) (t : AddCircle T) = _
  rw [compactTracePostcompose_apply, hDeq δ hδ,
    iteratedFDeriv_transverseSlice t k ((hSlice δ hδ t).of_le (by exact_mod_cast hk))]
  rfl

end GarrenBoozer.NearAxis
