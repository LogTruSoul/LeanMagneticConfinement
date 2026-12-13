import GarrenBoozer.NearAxis.FrenetSliceRegularity
import GarrenBoozer.NearAxis.BoozerProfileAssembly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace GarrenBoozer.NearAxis

open Geometry Filter Matrix Set
open scoped Topology

noncomputable section

private theorem frenetOffsets_represent (chart : Vec3 ℝ → Vec3 ℝ)
    (axis normal binormal tangent : ℝ → Vec3 ℝ)
    (hF : ∀ t, let F := frenetBasisColumns (normal t) (binormal t) (tangent t); Fᵀ * F = 1)
    (z : Vec3 ℝ) :
    let f := physicalFrameOffsets chart axis (fun s => ![normal s, binormal s, tangent s])
    chart z = frenetPosition (axis (z 2)) (normal (z 2)) (binormal (z 2)) (tangent (z 2))
      (f 0 z) (f 1 z) (f 2 z) := by
  intro f
  let F := frenetBasisColumns (normal (z 2)) (binormal (z 2)) (tangent (z 2))
  let Y := chart z-axis (z 2)
  have hCoords : (fun i => f i z) = Fᵀ *ᵥ Y := by
    ext i
    fin_cases i <;> rfl
  have hInv : F * Fᵀ = 1 := mul_eq_one_comm.mp (hF (z 2))
  have hLift : F *ᵥ (fun i => f i z) = Y := by
    rw [hCoords, mulVec_mulVec, hInv, one_mulVec]
  change frenetBasisColumns (normal (z 2)) (binormal (z 2)) (tangent (z 2)) *ᵥ
    (fun i => f i z) = Y at hLift
  rw [frenetBasisColumns_mulVec] at hLift
  change chart z = axis (z 2) + f 0 z • normal (z 2) +
    f 1 z • binormal (z 2) + f 2 z • tangent (z 2)
  calc
    chart z = axis (z 2) + Y := by simp [Y, add_sub_cancel]
    _ = _ := by rw [← hLift]; simp only [add_assoc]

/-- The coordinate derivatives of the physical chart agree with those
computed from its actual projections onto the Frenet frame. -/
theorem chartFrame_eq_physicalFrenet {chart : Vec3 ℝ → Vec3 ℝ}
    (axis normal binormal tangent : ℝ → Vec3 ℝ) (φ L κ τ : ℝ) (w : Transverse)
    (hChart : DifferentiableAt ℝ chart (transverseSlice φ w))
    (hF : ∀ t, let F := frenetBasisColumns (normal t) (binormal t) (tangent t); Fᵀ * F = 1)
    (hAxis : HasDerivAt axis (L • tangent φ) φ)
    (hNormal : HasDerivAt normal ((L*τ) • binormal φ - (L*κ) • tangent φ) φ)
    (hBinormal : HasDerivAt binormal ((-L*τ) • normal φ) φ)
    (hTangent : HasDerivAt tangent ((L*κ) • normal φ) φ) :
    let f := physicalFrameOffsets chart axis (fun s => ![normal s, binormal s, tangent s])
    chartFrame chart (transverseSlice φ w) =
      (actualFrenetTangents f φ L κ τ w).changeBasis
        (frenetBasisColumns (normal φ) (binormal φ) (tangent φ)) := by
  intro f
  have hf (i : Fin 3) : DifferentiableAt ℝ (f i) (transverseSlice φ w) := by
    apply physicalFrameOffsets_differentiableAt i w hChart hAxis.differentiableAt
    fin_cases i
    · exact hNormal.differentiableAt
    · exact hBinormal.differentiableAt
    · exact hTangent.differentiableAt
  exact chartFrame_eq_actualFrenet f axis normal binormal tangent φ L κ τ w hChart hf
    (Eventually.of_forall (frenetOffsets_represent chart axis normal binormal tangent hF))
    hAxis hNormal hBinormal hTangent

/-- The four geometric identities of Proposition 1 on a physical chart,
with its offsets and every scalar target taken from the original finite
Taylor data. Only the first toroidal derivative of the frame is used. -/
theorem physicalBoozer_geometricJets {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    (axis normal binormal tangent : ℝ → Vec3 ℝ) (B₀ N φ L κ τ a : ℝ)
    (hB₀ : 0 < B₀) (ha : 0 < a)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hB : ContinuousAt B (chart (transverseSlice φ 0))) (hb₀ : b (transverseSlice φ 0) ≠ 0)
    (hβ : ContDiffAt ℝ 2 β (transverseSlice φ 0))
    (hb : ContDiffAt ℝ 3 b (transverseSlice φ 0))
    (hChart : ContDiffAt ℝ 4 chart (transverseSlice φ 0))
    (hF : ∀ t, let F := frenetBasisColumns (normal t) (binormal t) (tangent t); Fᵀ * F = 1)
    (ho : (frenetBasisColumns (normal φ) (binormal φ) (tangent φ)).det = 1)
    (hAxis : HasDerivAt axis (L • tangent φ) φ)
    (hNormal : HasDerivAt normal ((L*τ) • binormal φ - (L*κ) • tangent φ) φ)
    (hBinormal : HasDerivAt binormal ((-L*τ) • normal φ) φ)
    (hTangent : HasDerivAt tangent ((L*κ) • normal φ) φ)
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ∃ χ rad, BoozerEquilibriumAt B chart p b β χ rad ι I G P (transverseSlice φ (r • w)) B₀ N) :
    let f := physicalFrameOffsets chart axis (fun s => ![normal s, binormal s, tangent s])
    let q := actualDiskJetData f φ
    let W := boozerPitchTaylor ι B₀ N a
    let R := boozerGeometricTargetsTaylor ι I G β b B₀ φ a
    JetEq 2 (q.rawJacobian L κ τ (R 0)) 0 ∧
    JetEq 3 (q.rawMetric L κ τ W (R 1)) 0 ∧
    JetEq 3 (q.rawCovariant L κ τ W (R 2) 0) 0 ∧
    JetEq 3 (q.rawCovariant L κ τ W (R 3) 1) 0 := by
  intro f q W R
  let F := frenetBasisColumns (normal φ) (binormal φ) (tangent φ)
  have hRadial (r : ℝ) : transverseSlice φ (r • transverseBasis 0) = radialCoordinateTrace φ r := by
    rw [transverseSlice_coordinates]
    simp [radialCoordinateTrace, transverseBasis]
  have hBasis : (transverseBasis 0 : Transverse) ≠ 0 := by
    intro h
    have h₀ := congrFun h (0 : Fin 2)
    simp [transverseBasis] at h₀
  have hRay := (hTube (transverseBasis 0) hBasis).mono (fun r h => hRadial r ▸ h)
  have hAxisPoint : transverseSlice φ 0 = radialCoordinateTrace φ 0 := by
    simpa only [zero_smul] using hRadial 0
  have hI₀ := axisCurrent_eq_zero_of_mhd_ray B₀ N φ (B₀*a/2) hB₀ (by positivity)
    (hAxisPoint ▸ hB) (hAxisPoint ▸ hChart.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))
    hI.continuousOn hRay
  obtain ⟨hW, hJ, hS, hA, hC⟩ :=
    boozerGeometricTargets_peano_explicit B₀ N φ a hB₀ ha hι hI hG hI₀ hb₀ hβ hb
  have hf (i : Fin 3) : ContDiffAt ℝ 4 (meridionalOffsets f φ i) 0 :=
    physicalFrameOffsets_transverse_regular axis _ φ hChart i
  have hfTor (i : Fin 3) : ContDiffAt ℝ 3 (meridionalOffsetsToroidal f φ i) 0 := by
    fin_cases i
    · exact physicalFrameOffsets_toroidal_regular 0 hChart hAxis hNormal
    · exact physicalFrameOffsets_toroidal_regular 1 hChart hAxis hBinormal
    · exact physicalFrameOffsets_toroidal_regular 2 hChart hAxis hTangent
  apply actualBoozer_geometricJets_of_mhd_transverseRegularity
    (B := B) (chart := chart) (p := p) (P₀ := P) B₀ N f φ L κ τ F W R
    hf hfTor (hF φ) ho _ hW hJ hS hA hC
  intro w hw
  filter_upwards [hTube w hw] with r hr
  obtain ⟨χ, rad, hEq⟩ := hr
  exact ⟨chartFrame_eq_physicalFrenet axis normal binormal tangent φ L κ τ (r • w)
    (hEq.chartSmooth.differentiableAt (by norm_num)) hF hAxis hNormal hBinormal hTangent,
    χ, rad, hEq⟩

end

end GarrenBoozer.NearAxis
