import GarrenBoozer.Vacuum.BoozerGauge
import GarrenBoozer.Vacuum.PeriodicBoozerGauge
import Mathlib.Analysis.Calculus.Deriv.Prod

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry Matrix

private def coordinate (i : Fin 3) : Vec3 ℝ →L[ℝ] ℝ := ContinuousLinearMap.proj i

private theorem polar_angular_line_theta (ψ θ φ : ℝ) :
    HasDerivAt (fun θ : ℝ => (![ψ,θ,φ] : Vec3 ℝ)) (Pi.single 1 1) θ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hasDerivAt_const θ ψ
  · change HasDerivAt (fun t : ℝ => t) ((Pi.single 1 1 : Vec3 ℝ) 1) θ
    rw [Pi.single_eq_same]
    exact hasDerivAt_id θ
  · simpa using hasDerivAt_const θ φ

private theorem polar_angular_line_phi (ψ θ φ : ℝ) :
    HasDerivAt (fun φ : ℝ => (![ψ,θ,φ] : Vec3 ℝ)) (Pi.single 2 1) φ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hasDerivAt_const φ ψ
  · simpa using hasDerivAt_const φ θ
  · change HasDerivAt (fun t : ℝ => t) ((Pi.single 2 1 : Vec3 ℝ) 2) φ
    rw [Pi.single_eq_same]
    exact hasDerivAt_id φ

/-- The expressions for both angular derivatives of β follow directly
from exact Cartesian vacuum closure in the ordinary angular Boozer chart. -/
theorem vacuum_Boozer_angular_beta_derivatives {B X : Vec3 ℝ → Vec3 ℝ}
    {I G : ℝ → ℝ} {beta : Vec3 ℝ → ℝ} {ψ θ φ : ℝ}
    (hB : DifferentiableAt ℝ B (X ![ψ,θ,φ])) (hX : ContDiffAt ℝ 2 X ![ψ,θ,φ])
    (hCurrent : curl B (X ![ψ,θ,φ]) = 0)
    (hBeta : DifferentiableAt ℝ beta ![ψ,θ,φ])
    (hI : DifferentiableAt ℝ I ψ) (hG : DifferentiableAt ℝ G ψ)
    (hCov : ∀ᶠ p in 𝓝 (![ψ,θ,φ] : Vec3 ℝ), ∀ v : Vec3 ℝ,
      pullbackDual B X p v = boozerOneForm (coordinate 0) (coordinate 1) (coordinate 2) beta I G p v) :
    HasDerivAt (fun t : ℝ => beta ![ψ,t,φ]) (deriv I ψ) θ ∧
      HasDerivAt (fun t : ℝ => beta ![ψ,θ,t]) (deriv G ψ) φ := by
  have hClosure := boozerOneForm_closed_of_vacuum hB hX hCurrent hCov
  have hv (i j : Fin 3) : fderiv ℝ (boozerCoordinateFunctions (coordinate 0) (coordinate 1)
      (coordinate 2) i) ![ψ,θ,φ] (Pi.single j 1) = if i = j then 1 else 0 := by
    fin_cases i <;> simp [boozerCoordinateFunctions,coordinate,ContinuousLinearMap.fderiv,Pi.single_apply,eq_comm]
  have hR := beta_angular_derivatives (fun j => Pi.single j 1)
    (coordinate 0).contDiff.contDiffAt (coordinate 1).contDiff.contDiffAt (coordinate 2).contDiff.contDiffAt
    hBeta (show DifferentiableAt ℝ I ((coordinate 0) ![ψ,θ,φ]) from hI)
    (show DifferentiableAt ℝ G ((coordinate 0) ![ψ,θ,φ]) from hG) hv hClosure
  have hθ := hBeta.hasFDerivAt.comp_hasDerivAt θ (polar_angular_line_theta ψ θ φ)
  have hφ := hBeta.hasFDerivAt.comp_hasDerivAt φ (polar_angular_line_phi ψ θ φ)
  have hI' : fderiv ℝ beta ![ψ,θ,φ] (Pi.single 1 1) = deriv I ψ := hR.1
  have hG' : fderiv ℝ beta ![ψ,θ,φ] (Pi.single 2 1) = deriv G ψ := hR.2
  exact ⟨hI' ▸ hθ,hG' ▸ hφ⟩

/-- Exact current-free geometry and the periodic angular Boozer
covector yield the flux-only profiles on the whole radial interval. -/
theorem vacuum_Boozer_profiles_of_exact_angular_chart {B X : Vec3 ℝ → Vec3 ℝ}
    {I G : ℝ → ℝ} {beta : Vec3 ℝ → ℝ} {L : ℝ}
    (hI : ContinuousOn I (Icc 0 L)) (hG : ContinuousOn G (Icc 0 L))
    (hID : DifferentiableOn ℝ I (Ioo 0 L)) (hGD : DifferentiableOn ℝ G (Ioo 0 L))
    (hI0 : I 0 = 0)
    (hThetaPer : ∀ ψ ∈ Ioo 0 L, ∀ φ, Function.Periodic (fun θ => beta ![ψ,θ,φ]) (2*Real.pi))
    (hPhiPer : ∀ ψ ∈ Ioo 0 L, ∀ θ, Function.Periodic (fun φ => beta ![ψ,θ,φ]) (2*Real.pi))
    (hGeom : ∀ ψ ∈ Ioo 0 L, ∀ θ φ,
      DifferentiableAt ℝ B (X ![ψ,θ,φ]) ∧ ContDiffAt ℝ 2 X ![ψ,θ,φ] ∧
      curl B (X ![ψ,θ,φ]) = 0 ∧ DifferentiableAt ℝ beta ![ψ,θ,φ])
    (hCov : ∀ ψ ∈ Ioo 0 L, ∀ θ φ, ∀ᶠ p in 𝓝 (![ψ,θ,φ] : Vec3 ℝ), ∀ v : Vec3 ℝ,
      pullbackDual B X p v = boozerOneForm (coordinate 0) (coordinate 1) (coordinate 2) beta I G p v) :
    (∀ ψ ∈ Icc 0 L, I ψ = 0 ∧ G ψ = G 0) ∧
    ∀ ψ ∈ Ioo 0 L, ∀ θ φ, beta ![ψ,θ,φ] = beta ![ψ,0,0] := by
  have hAngular (ψ : ℝ) (hψ : ψ ∈ Ioo 0 L) (θ φ : ℝ) := by
    obtain ⟨hb,hx,hc,hd⟩ := hGeom ψ hψ θ φ
    exact vacuum_Boozer_angular_beta_derivatives hb hx hc hd
      ((hID ψ hψ).differentiableAt (isOpen_Ioo.mem_nhds hψ))
      ((hGD ψ hψ).differentiableAt (isOpen_Ioo.mem_nhds hψ)) (hCov ψ hψ θ φ)
  exact vacuumBoozer_profiles_of_periodic_closure (by positivity) (by positivity)
    hI hG hID hGD hI0 hThetaPer hPhiPer
    (fun ψ hψ θ φ => (hAngular ψ hψ θ φ).1)
    (fun ψ hψ θ φ => (hAngular ψ hψ θ φ).2)

end GarrenBoozer.Vacuum
