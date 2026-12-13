import GarrenBoozer.NearAxis.FrenetFromCurve
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

namespace GarrenBoozer.NearAxis

open Geometry Filter Set Matrix
open scoped Topology

noncomputable section

def diskAxisCurve (chart : Vec3 ℝ → Vec3 ℝ) (φ : ℝ) : Vec3 ℝ :=
  chart (transverseSlice φ 0)

theorem diskAxisCurve_contDiff {chart : Vec3 ℝ → Vec3 ℝ} {φ : ℝ}
    (hChart : ContDiffAt ℝ 4 chart (transverseSlice φ 0)) :
    ContDiffAt ℝ 3 (diskAxisCurve chart) φ := by
  let L : ℝ →L[ℝ] Vec3 ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight basisPhi
  have hLine : ContDiffAt ℝ 3 (fun t : ℝ => transverseSlice t 0) φ := by
    have he : (fun t : ℝ => transverseSlice t 0) = L := by
      funext t
      change transverseInclusion 0 + t • basisPhi =
        (ContinuousLinearMap.id ℝ ℝ t) • basisPhi
      simp
    rw [he]
    exact L.contDiff.contDiffAt
  exact (hChart.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).comp φ hLine

/-- Nonsingularity of the spatial disk chart implies nonzero axis velocity
in its original toroidal parameter. -/
theorem diskAxisCurve_positiveSpeed {chart : Vec3 ℝ → Vec3 ℝ} {φ : ℝ}
    (hChart : DifferentiableAt ℝ chart (transverseSlice φ 0))
    (hInv : (fderiv ℝ chart (transverseSlice φ 0)).IsInvertible) :
    0 < deriv (diskAxisCurve chart) φ ⬝ᵥ deriv (diskAxisCurve chart) φ := by
  let D := fderiv ℝ chart (transverseSlice φ 0)
  have hLine := hChart.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_toroidalSliceLine φ 0)
  have hAxis : deriv (diskAxisCurve chart) φ = D basisPhi := hLine.deriv
  rw [hAxis]
  refine lt_of_le_of_ne (show 0 ≤ _ from Finset.sum_nonneg (fun i _ => mul_self_nonneg (D basisPhi i))) ?_
  intro h
  have hv : D basisPhi = 0 := dotProduct_self_eq_zero.mp h.symm
  have he : basisPhi = (0 : Vec3 ℝ) := hInv.injective (hv.trans (map_zero D).symm)
  have h₂ := congrFun he (2 : Fin 3)
  norm_num [basisPhi] at h₂

/-- Physical offset data start at transverse degree one. The actual
toroidal derivative also vanishes on the axis, since the offsets vanish
along the entire axis curve. -/
theorem diskAxisJetData_vanishesBelow {chart : Vec3 ℝ → Vec3 ℝ}
    (frame : ℝ → Fin 3 → Vec3 ℝ) (φ : ℝ)
    (hChart : DifferentiableAt ℝ chart (transverseSlice φ 0))
    (hFrame : ∀ i, DifferentiableAt ℝ (fun t => frame t i) φ) :
    (actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame) φ).VanishesBelow 1 := by
  let f := physicalFrameOffsets chart (diskAxisCurve chart) frame
  have hz : (transverseSlice φ 0) 2 = φ := by rw [transverseSlice_coordinates]; rfl
  have hAxis : HasDerivAt (diskAxisCurve chart)
      (fderiv ℝ chart (transverseSlice φ 0) basisPhi) φ :=
    hChart.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_toroidalSliceLine φ 0)
  intro i
  have hValue : meridionalOffsets f φ i 0 = 0 := by
    change frame ((transverseSlice φ 0) 2) i ⬝ᵥ
      (chart (transverseSlice φ 0)-diskAxisCurve chart ((transverseSlice φ 0) 2)) = 0
    rw [hz]
    simp [diskAxisCurve]
  have hTor : meridionalOffsetsToroidal f φ i 0 = 0 := by
    rw [physicalFrameOffsets_toroidal_formula i 0 hChart hAxis (hFrame i).hasDerivAt]
    simp [diskAxisCurve]
  constructor
  · intro a ha
    have he : a = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    subst a
    exact (diskTaylor_coeff_zero ..).trans hValue
  · intro a ha
    have he : a = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    subst a
    exact (diskTaylor_coeff_zero ..).trans hTor

/-- Geometric part of the finite-jet reduction directly from the physical
chart on a regular positive-curvature axis. The Frenet frame is computed
from the actual axis curve and its equations are discharged here. -/
theorem physicalBoozer_geometricJets_of_axisChart {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    (B₀ N φ a : ℝ) (hB₀ : 0 < B₀) (ha : 0 < a)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hB : ContinuousAt B (chart (transverseSlice φ 0))) (hb₀ : b (transverseSlice φ 0) ≠ 0)
    (hβ : ContDiffAt ℝ 2 β (transverseSlice φ 0))
    (hb : ContDiffAt ℝ 3 b (transverseSlice φ 0))
    (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hInv : ∀ t, (fderiv ℝ chart (transverseSlice t 0)).IsInvertible)
    (hCurv : ∀ t, let v := deriv (curveAxisTangent (diskAxisCurve chart)) t; 0 < v ⬝ᵥ v)
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ∃ χ rad, BoozerEquilibriumAt B chart p b β χ rad ι I G P (transverseSlice φ (r • w)) B₀ N) :
    let γ := diskAxisCurve chart
    let frame := fun t => ![curveAxisNormal γ t, curveAxisBinormal γ t, curveAxisTangent γ t]
    let q := actualDiskJetData (physicalFrameOffsets chart γ frame) φ
    let L := curveAxisSpeed γ φ
    let κ := curveAxisCurvature γ φ
    let τ := curveAxisTorsion γ φ
    let W := boozerPitchTaylor ι B₀ N a
    let R := boozerGeometricTargetsTaylor ι I G β b B₀ φ a
    JetEq 2 (q.rawJacobian L κ τ (R 0)) 0 ∧
    JetEq 3 (q.rawMetric L κ τ W (R 1)) 0 ∧
    JetEq 3 (q.rawCovariant L κ τ W (R 2) 0) 0 ∧
    JetEq 3 (q.rawCovariant L κ τ W (R 3) 1) 0 := by
  intro γ frame q L κ τ W R
  have hData (t : ℝ) := curveAxisFrenet_of_contDiff t (diskAxisCurve_contDiff (hChart t))
    (diskAxisCurve_positiveSpeed ((hChart t).differentiableAt (by norm_num)) (hInv t)) (hCurv t)
  obtain ⟨_, hOrientation, hAxis, hNormalTangent, hNormal, hBinormal⟩ := hData φ
  exact physicalBoozer_geometricJets (B := B) (chart := chart) (p := p) (P := P)
    γ (curveAxisNormal γ) (curveAxisBinormal γ) (curveAxisTangent γ) B₀ N φ L κ τ a
    hB₀ ha hι hI hG hB hb₀ hβ hb (hChart φ) (fun t => (hData t).1)
    hOrientation hAxis hNormal hBinormal hNormalTangent hTube

end

end GarrenBoozer.NearAxis
