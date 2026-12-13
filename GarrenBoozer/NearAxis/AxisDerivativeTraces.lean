import GarrenBoozer.Foundations.CompactSpatialDerivativeTraces
import GarrenBoozer.Foundations.PeriodicIntervalTrace
import GarrenBoozer.NearAxis.DiskDerivativeTaylor

namespace GarrenBoozer.NearAxis

open Geometry Filter Set
open scoped Topology

noncomputable section

private def compactMapRestriction {K S V : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace S] [CompactSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : C(S,K)) : C(K,V) →L[ℝ] C(S,V) := by
  let L : C(K,V) →ₗ[ℝ] C(S,V) :=
    { toFun := fun f => f.comp j
      map_add' := fun _ _ => ContinuousMap.ext (fun _ => rfl)
      map_smul' := fun _ _ => ContinuousMap.ext (fun _ => rfl) }
  refine L.mkContinuous 1 (fun f => ?_)
  exact (ContinuousMap.norm_le (L f) (by positivity)).mpr (fun x => by
    change ‖f (j x)‖ ≤ _
    simpa only [one_mul] using f.norm_coe_le_norm (j x))

private theorem spatialDerivative_periodic_at_axis {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T : ℝ} {X : Vec3 ℝ → V}
    (k : ℕ) (t : ℝ)
    (hPer : (fun z => X (T • basisPhi + z)) =ᶠ[𝓝 (transverseSlice t 0)] X) :
    iteratedFDeriv ℝ k X (transverseSlice (t+T) 0) =
      iteratedFDeriv ℝ k X (transverseSlice t 0) := by
  have h := (hPer.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
  rw [iteratedFDeriv_comp_add_left'] at h
  change iteratedFDeriv ℝ k X (T • basisPhi + transverseSlice t 0) =
    iteratedFDeriv ℝ k X (transverseSlice t 0) at h
  have he : T • basisPhi + transverseSlice t (0 : Transverse) = transverseSlice (t+T) 0 := by
    simp only [transverseSlice, map_zero, zero_add, add_smul, add_comm (t • basisPhi)]
  rwa [he] at h

/-- Restrict the original compact spatial derivative trace of the chart
to the axis and descend it to the toroidal circle, preserving its
parameter regularity in the uniform norm. Only the spatial order requested
by the derivative is required. -/
theorem axisDerivativeTrace_of_compactSpatialFamily {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {n : ℕ} {X : ℝ → Vec3 ℝ → V}
    (h : CompactSpatialDerivativeTraces K s n X) (k : ℕ) (hk : k ≤ n)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => X δ (T • basisPhi + z)) =ᶠ[𝓝 (transverseSlice t 0)] X δ) :
    ∃ A : ℝ → C(AddCircle T,Vec3 ℝ [×k]→L[ℝ] V), ContDiffOn ℝ 2 A s ∧
      ∀ δ ∈ s, ∀ t : ℝ, A δ (t : AddCircle T) = iteratedFDeriv ℝ k (X δ) (transverseSlice t 0) := by
  have hT : 0 < T := Fact.out
  let L : ℝ →L[ℝ] Vec3 ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight basisPhi
  have hLine (t : ℝ) : L t = transverseSlice t 0 := by
    change t • basisPhi = transverseInclusion 0 + t • basisPhi
    simp
  let j : C(Icc (0 : ℝ) T,K) := ⟨fun t => ⟨transverseSlice t.val 0,hK t t.2⟩,
    (show Continuous (fun t : Icc (0 : ℝ) T => transverseSlice t.val 0) by
      rw [show (fun t : Icc (0 : ℝ) T => transverseSlice t.val 0) = L ∘ Subtype.val from
        funext (fun t => (hLine t.val).symm)]
      exact L.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let E := Vec3 ℝ [×k]→L[ℝ] V
  let L₁ := compactMapRestriction (V := E) j
  let L₂ := periodicIntervalTrace (V := E) T hT
  have hL₁ : ContDiff ℝ 2 (L₁ : C(K,E) → C(Icc (0 : ℝ) T,E)) :=
    (compactMapRestriction (V := E) j).contDiff
  have hL₂ : ContDiff ℝ 2 (L₂ : C(Icc (0 : ℝ) T,E) → C(AddCircle T,E)) :=
    (periodicIntervalTrace (V := E) T hT).contDiff
  have hReg : ContDiffOn ℝ 2 (L₂ ∘ (L₁ ∘ h.trace k)) s :=
    hL₂.comp_contDiffOn (hL₁.comp_contDiffOn (h.parameterRegular k hk))
  refine ⟨L₂ ∘ (L₁ ∘ h.trace k), hReg, ?_⟩
  intro δ hδ t
  let f := (h.trace k δ).comp j
  have hF (v : Icc (0 : ℝ) T) : f v = iteratedFDeriv ℝ k (X δ) (transverseSlice v.val 0) :=
    h.traceActual k hk δ hδ (j v)
  have hf : f ⟨0, le_rfl, hT.le⟩ = f ⟨T, hT.le, le_rfl⟩ := by
    rw [hF, hF]
    simpa only [zero_add] using (spatialDerivative_periodic_at_axis k 0 (hPer δ hδ 0)).symm
  have hPeriodic : Function.Periodic (fun t : ℝ => iteratedFDeriv ℝ k (X δ) (transverseSlice t 0)) T :=
    fun t => spatialDerivative_periodic_at_axis k t (hPer δ hδ t)
  obtain ⟨z,hz,_⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  rw [zero_add] at hz
  let v : Icc (0 : ℝ) T := ⟨t-z • T,hz.1,hz.2.le⟩
  have hRep : (v.val : AddCircle T) = (t : AddCircle T) := by
    change ((t-z • T : ℝ) : AddCircle T) = (t : AddCircle T)
    rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period,zsmul_zero,sub_zero]
  change periodicIntervalTrace T hT f (t : AddCircle T) = _
  rw [← hRep, periodicIntervalTrace_apply_of_endpoints hT f hf v, hF]
  exact hPeriodic.sub_zsmul_eq (x := t) z

end

end GarrenBoozer.NearAxis
