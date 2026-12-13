import GarrenBoozer.NearAxis.FrenetSliceRegularity
import GarrenBoozer.Foundations.LinearJets

namespace GarrenBoozer.NearAxis

open Geometry Matrix Filter
open scoped Topology

noncomputable section

private def dotWith (n : Vec3 ℝ) : Vec3 ℝ →L[ℝ] ℝ :=
  ∑ j : Fin 3, n j • ContinuousLinearMap.proj j

private theorem dotWith_apply (n v : Vec3 ℝ) : dotWith n v = n ⬝ᵥ v := by
  simp [dotWith, dotProduct, smul_eq_mul]

theorem iteratedFDeriv_transverseSlice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec3 ℝ → V} (φ : ℝ) (k : ℕ) (h : ContDiffAt ℝ k f (transverseSlice φ 0))
    (v : Fin k → Transverse) :
    iteratedFDeriv ℝ k (f ∘ transverseSlice φ) 0 v =
      iteratedFDeriv ℝ k f (transverseSlice φ 0) (fun i => transverseInclusion (v i)) := by
  let F : Vec3 ℝ → V := fun z => f (φ • basisPhi + z)
  have hShift : ContDiffAt ℝ k (fun z : Vec3 ℝ => φ • basisPhi + z) 0 :=
    contDiffAt_const.add contDiffAt_id
  have h₀ : ContDiffAt ℝ k f ((φ • basisPhi + (0 : Vec3 ℝ))) := by
    simpa [transverseSlice] using h
  have hF : ContDiffAt ℝ k F (transverseInclusion 0) := by
    rw [map_zero]
    exact h₀.comp 0 hShift
  have he : f ∘ transverseSlice φ = F ∘ transverseInclusion := by
    funext u
    simp [F, transverseSlice, add_comm]
  have hD := congrArg (fun A : Transverse [×k]→L[ℝ] V => A v)
    (iteratedFDeriv_comp_linear_at transverseInclusion k hF)
  rw [he, hD, iteratedFDeriv_comp_add_left]
  simp [transverseSlice, add_comm]

private theorem iteratedFDeriv_dot_sub {f : Transverse → Vec3 ℝ} (a n : Vec3 ℝ)
    (k : ℕ) (hk : k ≠ 0) (h : ContDiffAt ℝ k f 0) :
    iteratedFDeriv ℝ k (fun v => n ⬝ᵥ (f v-a)) 0 =
      (dotWith n).compContinuousMultilinearMap (iteratedFDeriv ℝ k f 0) := by
  have he : (fun v => n ⬝ᵥ (f v-a)) = (dotWith n) ∘ fun v => f v-a := by
    funext v
    exact (dotWith_apply ..).symm
  rw [he, (dotWith n).iteratedFDeriv_comp_left (h.sub contDiffAt_const) le_rfl,
    iteratedFDeriv_sub_constant_at a hk h]

/-- Each genuine positive-degree Frenet-offset derivative is a fixed
frame contraction of the corresponding spatial chart derivative. -/
theorem physicalFrameOffsets_iteratedFDeriv {chart : Vec3 ℝ → Vec3 ℝ}
    (axis : ℝ → Vec3 ℝ) (frame : ℝ → Fin 3 → Vec3 ℝ) (φ : ℝ) (i : Fin 3)
    (k : ℕ) (hk : k ≠ 0) (hChart : ContDiffAt ℝ k chart (transverseSlice φ 0))
    (v : Fin k → Transverse) :
    iteratedFDeriv ℝ k (meridionalOffsets (physicalFrameOffsets chart axis frame) φ i) 0 v =
      frame φ i ⬝ᵥ iteratedFDeriv ℝ k chart (transverseSlice φ 0) (fun j => transverseInclusion (v j)) := by
  let F := chart ∘ transverseSlice φ
  have hSlice : ContDiffAt ℝ k (transverseSlice φ) 0 :=
    transverseInclusion.contDiff.contDiffAt.add contDiffAt_const
  have hF : ContDiffAt ℝ k F 0 := hChart.comp 0 hSlice
  have he : meridionalOffsets (physicalFrameOffsets chart axis frame) φ i =
      fun w => frame φ i ⬝ᵥ (F w-axis φ) := by
    funext w
    simp [meridionalOffsets, physicalFrameOffsets, F, transverseSlice_coordinates]
  rw [he, iteratedFDeriv_dot_sub (axis φ) (frame φ i) k hk hF]
  change dotWith (frame φ i) (iteratedFDeriv ℝ k F 0 v) = _
  rw [iteratedFDeriv_transverseSlice φ k hChart v]
  exact dotWith_apply ..

/-- A toroidal derivative costs one spatial order in a meridional jet.
The other term is exactly the derivative of the moving frame. -/
theorem physicalFrameOffsets_toroidal_iteratedFDeriv {chart : Vec3 ℝ → Vec3 ℝ}
    {axis : ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ} {φ : ℝ} {axis' frame' : Vec3 ℝ}
    (i : Fin 3) (k : ℕ) (hk : k ≠ 0)
    (hChart : ContDiffAt ℝ (k+1 : ℕ) chart (transverseSlice φ 0))
    (hAxis : HasDerivAt axis axis' φ) (hFrame : HasDerivAt (fun t => frame t i) frame' φ)
    (v : Fin k → Transverse) :
    iteratedFDeriv ℝ k (meridionalOffsetsToroidal (physicalFrameOffsets chart axis frame) φ i) 0 v =
      frame' ⬝ᵥ iteratedFDeriv ℝ k chart (transverseSlice φ 0) (fun j => transverseInclusion (v j)) +
      frame φ i ⬝ᵥ iteratedFDeriv ℝ (k+1) chart (transverseSlice φ 0)
        (Fin.snoc (fun j => transverseInclusion (v j)) basisPhi) := by
  let F := chart ∘ transverseSlice φ
  let D : Vec3 ℝ → Vec3 ℝ := fun z => fderiv ℝ chart z basisPhi
  let G := D ∘ transverseSlice φ
  have hSlice : ContDiffAt ℝ k (transverseSlice φ) 0 :=
    transverseInclusion.contDiff.contDiffAt.add contDiffAt_const
  have hC : ContDiffAt ℝ k chart (transverseSlice φ 0) :=
    hChart.of_le (by exact_mod_cast Nat.le_succ k)
  have hD : ContDiffAt ℝ k D (transverseSlice φ 0) :=
    (ContinuousLinearMap.apply ℝ (Vec3 ℝ) basisPhi).contDiff.contDiffAt.comp
      (transverseSlice φ 0) (hChart.fderiv_right (by push_cast; rfl))
  have hFG (t : Transverse → Vec3 ℝ) (ht : ContDiffAt ℝ k t 0) (a n : Vec3 ℝ) :
      ContDiffAt ℝ k (fun w => n ⬝ᵥ (t w-a)) 0 := by
    exact (dotWith n).contDiff.contDiffAt.comp 0 (ht.sub contDiffAt_const)
  have hF : ContDiffAt ℝ k F 0 := hC.comp 0 hSlice
  have hG : ContDiffAt ℝ k G 0 := hD.comp 0 hSlice
  have he : meridionalOffsetsToroidal (physicalFrameOffsets chart axis frame) φ i =ᶠ[𝓝 0]
      (fun w => frame' ⬝ᵥ (F w-axis φ)) + (fun w => frame φ i ⬝ᵥ (G w-axis')) := by
    have hNear := hChart.eventually (by simp)
    filter_upwards [hSlice.continuousAt.eventually hNear] with w hw
    exact physicalFrameOffsets_toroidal_formula i w (hw.differentiableAt (by positivity)) hAxis hFrame
  rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
    iteratedFDeriv_add_apply (hFG F hF (axis φ) frame') (hFG G hG axis' (frame φ i)),
    iteratedFDeriv_dot_sub (axis φ) frame' k hk hF,
    iteratedFDeriv_dot_sub axis' (frame φ i) k hk hG]
  change dotWith frame' (iteratedFDeriv ℝ k F 0 v) +
    dotWith (frame φ i) (iteratedFDeriv ℝ k G 0 v) = _
  rw [iteratedFDeriv_transverseSlice φ k hC v, iteratedFDeriv_transverseSlice φ k hD v,
    iteratedFDeriv_directional_at basisPhi k hChart, dotWith_apply, dotWith_apply]

end

end GarrenBoozer.NearAxis
