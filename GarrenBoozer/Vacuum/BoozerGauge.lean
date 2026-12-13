import GarrenBoozer.Geometry.DiskForceBalance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Ring.Periodic

namespace GarrenBoozer.Vacuum

open Geometry Filter Matrix
open scoped Topology

/-- A continuously differentiable periodic primitive with constant
derivative forces that derivative to vanish. -/
theorem periodic_constant_derivative (f : ℝ → ℝ) (T c : ℝ) (hT : 0 < T)
    (hP : Function.Periodic f T) (h : ∀ t, HasDerivAt f c t) : c = 0 := by
  obtain ⟨y,_,hy⟩ := exists_deriv_eq_slope f hT
    (fun _ _ => (h _).continuousAt.continuousWithinAt)
    (fun _ _ => (h _).differentiableAt.differentiableWithinAt)
  have hper : f T = f 0 := by simpa using hP 0
  rwa [(h y).deriv, hper, sub_self, zero_div] at hy

def boozerCoordinateFunctions (ψ θ φ : Vec3 ℝ → ℝ) : Fin 3 → Vec3 ℝ → ℝ :=
  ![ψ,θ,φ]

/-- The Euclidean current-free condition yields closure of the actual
covariant one-form on a local regular chart. -/
theorem boozerOneForm_closed_of_vacuum {B chart : Vec3 ℝ → Vec3 ℝ}
    {ψ θ φ β : Vec3 ℝ → ℝ} {I G : ℝ → ℝ} {a : Vec3 ℝ}
    (hB : DifferentiableAt ℝ B (chart a)) (hchart : ContDiffAt ℝ 2 chart a)
    (hcurl : curl B (chart a) = 0)
    (hcov : ∀ᶠ t in 𝓝 a, ∀ v, pullbackDual B chart t v = boozerOneForm ψ θ φ β I G t v) :
    ∀ x y, alternatingDerivative (boozerOneForm ψ θ φ β I G) a x y = 0 := by
  intro x y
  have hx : (pullbackDual B chart · x) =ᶠ[𝓝 a] (boozerOneForm ψ θ φ β I G · x) :=
    hcov.mono fun _ h => h x
  have hy : (pullbackDual B chart · y) =ᶠ[𝓝 a] (boozerOneForm ψ θ φ β I G · y) :=
    hcov.mono fun _ h => h y
  unfold alternatingDerivative
  rw [← hx.fderiv_eq, ← hy.fderiv_eq]
  change alternatingDerivative (pullbackDual B chart) a x y = 0
  rw [alternatingDerivative_pullbackDual hB hchart, exteriorOf_eq_curl_cross]
  change (curl B (chart a) ⨯₃ fderiv ℝ chart a x) ⬝ᵥ fderiv ℝ chart a y = 0
  rw [hcurl]
  simp

/-- The angular rows of the vacuum closedness condition in local Boozer
coordinates. The supplied vectors are dual to the three local coordinates. -/
theorem beta_angular_derivatives {ψ θ φ β : Vec3 ℝ → ℝ} {I G : ℝ → ℝ}
    {a : Vec3 ℝ} (v : Fin 3 → Vec3 ℝ)
    (hψ : ContDiffAt ℝ 2 ψ a) (hθ : ContDiffAt ℝ 2 θ a) (hφ : ContDiffAt ℝ 2 φ a)
    (hβ : DifferentiableAt ℝ β a) (hI : DifferentiableAt ℝ I (ψ a))
    (hG : DifferentiableAt ℝ G (ψ a))
    (hv : ∀ i j, fderiv ℝ (boozerCoordinateFunctions ψ θ φ i) a (v j) = if i = j then 1 else 0)
    (hc : ∀ x y, alternatingDerivative (boozerOneForm ψ θ φ β I G) a x y = 0) :
    fderiv ℝ β a (v 1) = deriv I (ψ a) ∧
      fderiv ℝ β a (v 2) = deriv G (ψ a) := by
  have h1 := hc (v 0) (v 1)
  have h2 := hc (v 0) (v 2)
  rw [alternatingDerivative_boozerOneForm hψ hθ hφ hβ hI hG] at h1 h2
  have a00 : fderiv ℝ ψ a (v 0) = 1 := by simpa [boozerCoordinateFunctions] using hv 0 0
  have a01 : fderiv ℝ ψ a (v 1) = 0 := by simpa [boozerCoordinateFunctions] using hv 0 1
  have a02 : fderiv ℝ ψ a (v 2) = 0 := by simpa [boozerCoordinateFunctions] using hv 0 2
  have a10 : fderiv ℝ θ a (v 0) = 0 := by simpa [boozerCoordinateFunctions] using hv 1 0
  have a11 : fderiv ℝ θ a (v 1) = 1 := by simpa [boozerCoordinateFunctions] using hv 1 1
  have a12 : fderiv ℝ θ a (v 2) = 0 := by simpa [boozerCoordinateFunctions] using hv 1 2
  have a20 : fderiv ℝ φ a (v 0) = 0 := by simpa [boozerCoordinateFunctions] using hv 2 0
  have a21 : fderiv ℝ φ a (v 1) = 0 := by simpa [boozerCoordinateFunctions] using hv 2 1
  have a22 : fderiv ℝ φ a (v 2) = 1 := by simpa [boozerCoordinateFunctions] using hv 2 2
  simp [a00,a01,a02,a10,a11,a12,a20,a21,a22] at h1 h2
  exact ⟨sub_eq_zero.mp h1 |>.symm,sub_eq_zero.mp h2 |>.symm⟩

/-- The gauge shift is a local change of angular lift. The additive
antiderivative carries the exact flux part of the covariant field. -/
theorem local_vacuum_boozer_gauge {ψ θ φ β : Vec3 ℝ → ℝ} {I G F : ℝ → ℝ}
    {a : Vec3 ℝ} (x : Vec3 ℝ) (G₀ : ℝ)
    (hψ : DifferentiableAt ℝ ψ a) (hφ : DifferentiableAt ℝ φ a)
    (hI : I (ψ a) = 0) (hG : G (ψ a) = G₀) (h₀ : G₀ ≠ 0)
    (hF : HasDerivAt F (β a/G₀) (ψ a)) :
    boozerOneForm ψ θ φ β I G a x =
      G₀ * fderiv ℝ (fun u => φ u+F (ψ u)) a x := by
  have hcomp := hF.hasFDerivAt.comp a hψ.hasFDerivAt
  have h := (hφ.hasFDerivAt.add hcomp).fderiv
  rw [show fderiv ℝ (fun u => φ u+F (ψ u)) a = _ from h]
  simp [boozerOneForm,hI,hG]
  field_simp

end GarrenBoozer.Vacuum
