import GarrenBoozer.NearAxis.ActualOffsetJets
import GarrenBoozer.Geometry.FrameChange
import GarrenBoozer.Geometry.Frenet
import GarrenBoozer.Geometry.DiskPullback
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Identification of the actual disk chart derivatives with the Frenet
components whose genuine Taylor polynomials supply the raw rows. -/

namespace GarrenBoozer.NearAxis

open Geometry Filter Matrix
open scoped Topology

noncomputable section

def frenetBasisColumns (N B T : Vec3 ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![N i, B i, T i] j

theorem frenetBasisColumns_mulVec (N B T q : Vec3 ℝ) :
    frenetBasisColumns N B T *ᵥ q = q 0 • N + q 1 • B + q 2 • T := by
  ext i
  simp [frenetBasisColumns, mulVec, dotProduct, Fin.sum_univ_three, smul_eq_mul, mul_comm]

private theorem hasDerivAt_transverseSliceLine (φ : ℝ) (w : Transverse) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => transverseSlice φ (w+t • transverseBasis i))
      (Pi.single i.castSucc (1 : ℝ)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => w+t • transverseBasis i) (transverseBasis i) 0 := by
    change HasDerivAt ((fun _ : ℝ => w) + fun t => t • transverseBasis i) _ _
    simpa only [id_eq, zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) w).add ((hasDerivAt_id 0).smul_const (transverseBasis i))
  have hslice : HasFDerivAt (transverseSlice φ) transverseInclusion w :=
    transverseInclusion.hasFDerivAt.add_const _
  have hc := hslice.comp_hasDerivAt_of_eq 0 hline (by simp)
  rwa [transverseInclusion_basis] at hc

theorem hasDerivAt_toroidalSliceLine (φ : ℝ) (w : Transverse) :
    HasDerivAt (fun t : ℝ => transverseSlice t w) basisPhi φ := by
  change HasDerivAt ((fun _ : ℝ => transverseInclusion w) + fun t => t • basisPhi) basisPhi φ
  simpa only [id_eq, zero_add, one_smul] using
    (hasDerivAt_const φ (transverseInclusion w)).add ((hasDerivAt_id φ).smul_const basisPhi)

/-- At a point of a regular chart written in Frenet offsets, its physical
coordinate vectors are the basis lifts of the actual Frenet component
vectors. Only the displayed first derivatives enter this identity. -/
theorem chartFrame_eq_actualFrenet {chart : Vec3 ℝ → Vec3 ℝ} (f : Fin 3 → Vec3 ℝ → ℝ)
    (axis normal binormal tangent : ℝ → Vec3 ℝ) (φ L κ τ : ℝ) (w : Transverse)
    (hChart : DifferentiableAt ℝ chart (transverseSlice φ w))
    (hf : ∀ j, DifferentiableAt ℝ (f j) (transverseSlice φ w))
    (hRep : chart =ᶠ[𝓝 (transverseSlice φ w)] fun x =>
      frenetPosition (axis (x 2)) (normal (x 2)) (binormal (x 2)) (tangent (x 2))
        (f 0 x) (f 1 x) (f 2 x))
    (hAxis : HasDerivAt axis (L • tangent φ) φ)
    (hNormal : HasDerivAt normal ((L*τ) • binormal φ - (L*κ) • tangent φ) φ)
    (hBinormal : HasDerivAt binormal ((-L*τ) • normal φ) φ)
    (hTangent : HasDerivAt tangent ((L*κ) • normal φ) φ) :
    let e : TangentFrame ℝ :=
      ⟨fun j => transversePartial (meridionalOffsets f φ j) 0 w,
       fun j => transversePartial (meridionalOffsets f φ j) 1 w,
       fun j => actualDiskToroidalTangent f φ L κ τ j w⟩
    chartFrame chart (transverseSlice φ w) =
      e.changeBasis (frenetBasisColumns (normal φ) (binormal φ) (tangent φ)) := by
  intro e
  let a := transverseSlice φ w
  let F := frenetBasisColumns (normal φ) (binormal φ) (tangent φ)
  have htr (i : Fin 2) :
      fderiv ℝ chart a (Pi.single i.castSucc (1 : ℝ)) =
        F *ᵥ (fun j => transversePartial (meridionalOffsets f φ j) i w) := by
    let line : ℝ → Vec3 ℝ := fun t => transverseSlice φ (w+t • transverseBasis i)
    have hline := hasDerivAt_transverseSliceLine φ w i
    have ha : a = line 0 := by simp [line, a]
    have ht : Tendsto line (𝓝 0) (𝓝 a) := by
      rw [ha]
      exact hline.continuousAt.tendsto
    have hg (j : Fin 3) : HasDerivAt (f j ∘ line)
        (transversePartial (meridionalOffsets f φ j) i w) 0 := by
      change HasDerivAt (f j ∘ line) (transversePartial (f j ∘ transverseSlice φ) i w) 0
      rw [transversePartial_slice (hf j)]
      exact (hf j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline ha
    have hphys := hChart.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline ha
    have hfr := hasDerivAt_frenetPosition_transverse
      (axis φ) (normal φ) (binormal φ) (tangent φ) (hg 0) (hg 1) (hg 2)
    have heq : chart ∘ line =ᶠ[𝓝 0] (fun t =>
        frenetPosition (axis φ) (normal φ) (binormal φ) (tangent φ)
          ((f 0 ∘ line) t) ((f 1 ∘ line) t) ((f 2 ∘ line) t)) := by
      filter_upwards [hRep.comp_tendsto ht] with t hr
      simpa [line, Function.comp_def, transverseSlice_coordinates] using hr
    rw [frenetBasisColumns_mulVec]
    exact hphys.deriv.symm.trans (heq.deriv_eq.trans hfr.deriv)
  have hφ : fderiv ℝ chart a basisPhi = F *ᵥ e.ePhi := by
    let line := fun t : ℝ => transverseSlice t w
    have hline := hasDerivAt_toroidalSliceLine φ w
    have ht : Tendsto line (𝓝 φ) (𝓝 a) := hline.continuousAt.tendsto
    have hphys := hChart.hasFDerivAt.comp_hasDerivAt φ hline
    have hs (j : Fin 3) : HasDerivAt (f j ∘ line) (meridionalOffsetsToroidal f φ j w) φ :=
      (hf j).hasFDerivAt.comp_hasDerivAt φ hline
    have hfr := hasDerivAt_frenetPosition_toroidal hAxis hNormal hBinormal hTangent
      (hs 0) (hs 1) (hs 2)
    have heq : chart ∘ line =ᶠ[𝓝 φ] (fun t =>
        frenetPosition (axis t) (normal t) (binormal t) (tangent t)
          ((f 0 ∘ line) t) ((f 1 ∘ line) t) ((f 2 ∘ line) t)) := by
      filter_upwards [hRep.comp_tendsto ht] with t hr
      simpa [line, Function.comp_def, transverseSlice_coordinates] using hr
    rw [frenetBasisColumns_mulVec]
    refine hphys.deriv.symm.trans (heq.deriv_eq.trans (hfr.deriv.trans ?_))
    ext j
    simp [e, actualDiskToroidalTangent, meridionalOffsets, line, smul_eq_mul]
    ring_nf
    simp
  change TangentFrame.mk (fderiv ℝ chart a basisU) (fderiv ℝ chart a basisV)
    (fderiv ℝ chart a basisPhi) = e.changeBasis F
  have hu : basisU = Pi.single (0 : Fin 2).castSucc (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [basisU, Pi.single_apply]
  have hv : basisV = Pi.single (1 : Fin 2).castSucc (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [basisV, Pi.single_apply]
  rw [hu, hv, htr, htr, hφ]
  rfl

end

end GarrenBoozer.NearAxis
