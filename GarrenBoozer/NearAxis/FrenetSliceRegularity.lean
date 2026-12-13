import GarrenBoozer.NearAxis.ActualFrenetFrame

/-! The finite transverse regularity of the Frenet offsets follows
from the spatial chart and only one angular derivative of the frame.
The frame is held fixed along each meridional slice. -/

namespace GarrenBoozer.NearAxis

open Filter Geometry Matrix
open scoped Topology BigOperators

noncomputable section

def physicalFrameOffsets (chart : Vec3 ℝ → Vec3 ℝ)
    (axis : ℝ → Vec3 ℝ) (frame : ℝ → Fin 3 → Vec3 ℝ) :
    Fin 3 → Vec3 ℝ → ℝ :=
  fun i a => frame (a 2) i ⬝ᵥ (chart a-axis (a 2))

theorem hasDerivAt_frameDot {f g : ℝ → Vec3 ℝ} {x : ℝ} {df dg : Vec3 ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (df ⬝ᵥ g x+f x ⬝ᵥ dg) x := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  let E : Vec3 ℝ →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hf' : HasDerivAt (fun t => f t i) (df i) x := E.hasFDerivAt.comp_hasDerivAt x hf
  have hg' : HasDerivAt (fun t => g t i) (dg i) x := E.hasFDerivAt.comp_hasDerivAt x hg
  exact hf'.mul hg'

private theorem contDiffAt_fixedFrameDot {u : Transverse → Vec3 ℝ}
    {n : WithTop ℕ∞} (c : Vec3 ℝ) (h : ContDiffAt ℝ n u 0) :
    ContDiffAt ℝ n (fun w => c ⬝ᵥ u w) 0 := by
  simp only [dotProduct]
  apply ContDiffAt.sum
  intro i _
  let E : Vec3 ℝ →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  exact contDiffAt_const.mul (E.contDiff.contDiffAt.comp 0 h)

theorem physicalFrameOffsets_transverse_regular {chart : Vec3 ℝ → Vec3 ℝ}
    (axis : ℝ → Vec3 ℝ) (frame : ℝ → Fin 3 → Vec3 ℝ) (φ : ℝ)
    (hChart : ContDiffAt ℝ 4 chart (transverseSlice φ 0)) (i : Fin 3) :
    ContDiffAt ℝ 4 (meridionalOffsets (physicalFrameOffsets chart axis frame) φ i) 0 := by
  have hs : ContDiffAt ℝ 4 (transverseSlice φ) (0 : Transverse) :=
    transverseInclusion.contDiff.contDiffAt.add contDiffAt_const
  have hp : ContDiffAt ℝ 4 (fun w => chart (transverseSlice φ w)-axis φ) 0 :=
    (hChart.comp 0 hs).sub contDiffAt_const
  have he : meridionalOffsets (physicalFrameOffsets chart axis frame) φ i =
      fun w => frame φ i ⬝ᵥ (chart (transverseSlice φ w)-axis φ) := by
    funext w
    change frame ((transverseSlice φ w) 2) i ⬝ᵥ
      (chart (transverseSlice φ w)-axis ((transverseSlice φ w) 2)) = _
    have hz : (transverseSlice φ w) 2 = φ := by rw [transverseSlice_coordinates]; rfl
    rw [hz]
  rw [he]
  exact contDiffAt_fixedFrameDot (frame φ i) hp

set_option maxHeartbeats 400000 in
theorem physicalFrameOffsets_differentiableAt {chart : Vec3 ℝ → Vec3 ℝ}
    {axis : ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ} {φ : ℝ} (i : Fin 3) (w : Transverse)
    (hChart : DifferentiableAt ℝ chart (transverseSlice φ w))
    (hAxis : DifferentiableAt ℝ axis φ)
    (hFrame : DifferentiableAt ℝ (fun t => frame t i) φ) :
    DifferentiableAt ℝ (physicalFrameOffsets chart axis frame i) (transverseSlice φ w) := by
  let a := transverseSlice φ w
  have hAngle : a 2 = φ := by simp [a, transverseSlice_coordinates]
  let toroidalProjection : Vec3 ℝ →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have hTrig : DifferentiableAt ℝ (fun z : Vec3 ℝ => z 2) a :=
    toroidalProjection.differentiableAt
  have hFrameAt : DifferentiableAt ℝ (fun t => frame t i) (a 2) := by
    rw [hAngle]
    exact hFrame
  have hAxisAt : DifferentiableAt ℝ axis (a 2) := by
    rw [hAngle]
    exact hAxis
  have hFrame' : DifferentiableAt ℝ (fun z : Vec3 ℝ => frame (z 2) i) a := by
    change DifferentiableAt ℝ ((fun t => frame t i) ∘ fun z : Vec3 ℝ => z 2) a
    exact hFrameAt.comp a hTrig
  have hAxis' : DifferentiableAt ℝ (fun z : Vec3 ℝ => axis (z 2)) a := by
    change DifferentiableAt ℝ (axis ∘ fun z : Vec3 ℝ => z 2) a
    exact hAxisAt.comp a hTrig
  have hRest : DifferentiableAt ℝ (fun z => chart z-axis (z 2)) a :=
    hChart.sub hAxis'
  change DifferentiableAt ℝ (fun z => frame (z 2) i ⬝ᵥ (chart z-axis (z 2))) a
  unfold dotProduct
  have hs : DifferentiableAt ℝ (∑ j : Fin 3,
      fun z : Vec3 ℝ => frame (z 2) i j * (chart z-axis (z 2)) j) a := by
    apply DifferentiableAt.sum
    intro j _
    let E : Vec3 ℝ →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
    exact (E.differentiableAt.comp a hFrame').mul (E.differentiableAt.comp a hRest)
  have he : (∑ j : Fin 3, fun z : Vec3 ℝ => frame (z 2) i j * (chart z-axis (z 2)) j) =
      (fun z : Vec3 ℝ => ∑ j : Fin 3, frame (z 2) i j * (chart z-axis (z 2)) j) := by
    ext z
    rw [Finset.sum_apply]
  rwa [he] at hs

set_option maxHeartbeats 400000 in
theorem physicalFrameOffsets_toroidal_formula {chart : Vec3 ℝ → Vec3 ℝ}
    {axis : ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ} {φ : ℝ} {axis' frame' : Vec3 ℝ}
    (i : Fin 3) (w : Transverse)
    (hChart : DifferentiableAt ℝ chart (transverseSlice φ w))
    (hAxis : HasDerivAt axis axis' φ) (hFrame : HasDerivAt (fun t => frame t i) frame' φ) :
    meridionalOffsetsToroidal (physicalFrameOffsets chart axis frame) φ i w =
      frame' ⬝ᵥ (chart (transverseSlice φ w)-axis φ)+
        frame φ i ⬝ᵥ (fderiv ℝ chart (transverseSlice φ w) basisPhi-axis') := by
  let a := transverseSlice φ w
  have hf := physicalFrameOffsets_differentiableAt i w hChart hAxis.differentiableAt
    hFrame.differentiableAt
  have hLine := hasDerivAt_toroidalSliceLine φ w
  have hPhysical := hf.hasFDerivAt.comp_hasDerivAt φ hLine
  have hChartLine : HasDerivAt (fun t => chart (transverseSlice t w)) (fderiv ℝ chart a basisPhi) φ :=
    hChart.hasFDerivAt.comp_hasDerivAt φ hLine
  have hProduct := hasDerivAt_frameDot hFrame (hChartLine.sub hAxis)
  have hProduct' : HasDerivAt ((physicalFrameOffsets chart axis frame i) ∘ fun t => transverseSlice t w)
      (frame' ⬝ᵥ (chart a-axis φ)+frame φ i ⬝ᵥ (fderiv ℝ chart a basisPhi-axis')) φ := by
    have he : ((physicalFrameOffsets chart axis frame i) ∘ fun t => transverseSlice t w) =
        fun t => frame t i ⬝ᵥ (chart (transverseSlice t w)-axis t) := by
      funext z
      change frame ((transverseSlice z w) 2) i ⬝ᵥ
        (chart (transverseSlice z w)-axis ((transverseSlice z w) 2)) = _
      have hz : (transverseSlice z w) 2 = z := by rw [transverseSlice_coordinates]; rfl
      rw [hz]
    rw [he]
    exact hProduct
  exact hPhysical.deriv.symm.trans hProduct'.deriv

theorem physicalFrameOffsets_toroidal_regular {chart : Vec3 ℝ → Vec3 ℝ}
    {axis : ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ} {φ : ℝ} {axis' frame' : Vec3 ℝ}
    (i : Fin 3) (hChart : ContDiffAt ℝ 4 chart (transverseSlice φ 0))
    (hAxis : HasDerivAt axis axis' φ) (hFrame : HasDerivAt (fun t => frame t i) frame' φ) :
    ContDiffAt ℝ 3 (meridionalOffsetsToroidal (physicalFrameOffsets chart axis frame) φ i) 0 := by
  have hSlice : ContDiffAt ℝ 3 (transverseSlice φ) (0 : Transverse) :=
    transverseInclusion.contDiff.contDiffAt.add contDiffAt_const
  have hf : ContDiffAt ℝ 3 (fun w => chart (transverseSlice φ w)-axis φ) 0 :=
    ((hChart.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).comp 0 hSlice).sub contDiffAt_const
  have hDerivative : ContDiffAt ℝ 3 (fun z => fderiv ℝ chart z basisPhi) (transverseSlice φ 0) :=
    (hChart.fderiv_right (by norm_num : (3 : WithTop ℕ∞)+1 ≤ 4)).clm_apply contDiffAt_const
  have hdΦ : ContDiffAt ℝ 3 (fun w => fderiv ℝ chart (transverseSlice φ w) basisPhi-axis') 0 :=
    (hDerivative.comp 0 hSlice).sub contDiffAt_const
  have h := (contDiffAt_fixedFrameDot frame' hf).add (contDiffAt_fixedFrameDot (frame φ i) hdΦ)
  apply h.congr_of_eventuallyEq
  have hNear : ∀ᶠ a in 𝓝 (transverseSlice φ 0), ContDiffAt ℝ 4 chart a :=
    hChart.eventually (by norm_num)
  filter_upwards [hSlice.continuousAt.tendsto.eventually hNear] with w hw
  exact physicalFrameOffsets_toroidal_formula i w (hw.differentiableAt (by norm_num)) hAxis hFrame

end

end GarrenBoozer.NearAxis
