import GarrenBoozer.Foundations.CompactSpatialDerivativeTraces
import Mathlib.Topology.ContinuousMap.Algebra

namespace GarrenBoozer

open Filter Set Topology

private noncomputable def traceRestrict {J K V : Type*} [TopologicalSpace J] [CompactSpace J]
    [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : C(J,K)) : C(K,V) →L[ℝ] C(J,V) := by
  let L : C(K,V) →ₗ[ℝ] C(J,V) :=
    { toFun := fun f => f.comp j
      map_add' := fun _ _ => ContinuousMap.ext (fun _ => rfl)
      map_smul' := fun _ _ => ContinuousMap.ext (fun _ => rfl) }
  refine L.mkContinuous 1 (fun f => (ContinuousMap.norm_le _ (by positivity)).mpr (fun x => ?_))
  change ‖f (j x)‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using f.norm_coe_le_norm (j x)

/-- The finite compact trace data are preserved by equality on a
parameter-spatial neighborhood. The spatial compact set can be shrunk. -/
noncomputable def CompactSpatialDerivativeTracesAt.congr_germ
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {δ : ℝ} {x : E} {f g : ℝ → E → F}
    (h : CompactSpatialDerivativeTracesAt n f δ x)
    (hEq : (fun p : ℝ × E => f p.1 p.2) =ᶠ[𝓝 (δ,x)] fun p => g p.1 p.2) :
    CompactSpatialDerivativeTracesAt n g δ x := by
  apply Classical.choice
  let : CompactSpace h.spatialDomain := h.spatialCompact
  have hmem : {p : ℝ × E | f p.1 p.2 = g p.1 p.2} ∈ 𝓝 (δ,x) := hEq
  obtain ⟨s,U,hs,hδ,hU,hx,hprod⟩ := mem_nhds_prod_iff'.mp hmem
  have hNeighborhood : h.spatialDomain ∩ U ∈ 𝓝 x :=
    inter_mem h.spatialNeighborhood (hU.mem_nhds hx)
  obtain ⟨r,hr,hRadius⟩ := Metric.mem_nhds_iff.mp hNeighborhood
  let K := Metric.closedBall x (r/2)
  have hK : K ⊆ h.spatialDomain ∩ U :=
    (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans hRadius
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_iff_compactSpace.mpr h.spatialCompact).of_isClosed_subset Metric.isClosed_closedBall
      (fun y hy => (hK hy).1))
  let inclusion : C(K,h.spatialDomain) :=
    ⟨fun y => ⟨y.1,(hK y.2).1⟩, continuous_subtype_val.subtype_mk _⟩
  let A (k : ℕ) : ℝ → C(K,E [×k]→L[ℝ] F) :=
    traceRestrict (V := E [×k]→L[ℝ] F) inclusion ∘ h.data.trace k
  have same (t : ℝ) (ht : t ∈ s) (y : E) (hy : y ∈ U) : g t =ᶠ[𝓝 y] f t := by
    filter_upwards [hU.mem_nhds hy] with z hz
    have he : f t z = g t z := hprod (show (t,z) ∈ s ×ˢ U from ⟨ht,hz⟩)
    exact he.symm
  refine ⟨⟨K,inferInstance,Metric.closedBall_mem_nhds _ (by positivity),
    h.parameterDomain ∩ s,h.parameterOpen.inter hs,⟨h.parameterMember,hδ⟩,⟨A,?_,?_,?_⟩⟩⟩
  · intro k hk
    exact (traceRestrict (V := E [×k]→L[ℝ] F) inclusion).contDiff.comp_contDiffOn
      ((h.data.parameterRegular k hk).mono inter_subset_left)
  · intro k hk t ht y
    change (h.data.trace k t) (inclusion y) = iteratedFDeriv ℝ k (g t) y.val
    rw [h.data.traceActual k hk t ht.1 (inclusion y)]
    exact ((same t ht.2 y.val (hK y.2).2).iteratedFDeriv ℝ k).eq_of_nhds.symm
  · intro t ht y hy
    exact (h.data.spatialRegular t ht.1 y (hK hy).1).congr_of_eventuallyEq
      (same t ht.2 y (hK hy).2)

end GarrenBoozer
