import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The Euclidean force law in the exterior-form convention of the manuscript. -/

namespace GarrenBoozer.Geometry

open Matrix

abbrev Vec3 (K : Type*) := Fin 3 → K

def basisU {K : Type*} [Zero K] [One K] : Vec3 K := ![1, 0, 0]
def basisV {K : Type*} [Zero K] [One K] : Vec3 K := ![0, 1, 0]
def basisPhi {K : Type*} [Zero K] [One K] : Vec3 K := ![0, 0, 1]

theorem basis_expansion {K : Type*} [CommRing K] (x : Vec3 K) :
    x = x 0 • basisU + x 1 • basisV + x 2 • basisPhi := by
  ext i
  fin_cases i <;> simp [basisU, basisV, basisPhi]

/-- Curl in a positively oriented Euclidean frame. The columns of `db` are the
derivatives of the vector field along the three coordinate unit vectors. -/
def curlOf {K : Type*} [Ring K] (db : Fin 3 → Vec3 K) : Vec3 K :=
  ![db 1 2 - db 2 1, db 2 0 - db 0 2, db 0 1 - db 1 0]

/-- The antisymmetric derivative of the Euclidean dual one-form. -/
def exteriorOf {K : Type*} [CommRing K] (db : Vec3 K →ₗ[K] Vec3 K)
    (x y : Vec3 K) : K := db x ⬝ᵥ y - db y ⬝ᵥ x

theorem exteriorOf_eq_curl_cross {K : Type*} [CommRing K] (db : Vec3 K →ₗ[K] Vec3 K)
    (x y : Vec3 K) :
    exteriorOf db x y = (curlOf ![db basisU, db basisV, db basisPhi] ⨯₃ x) ⬝ᵥ y := by
  have hx : db x = x 0 • db basisU + x 1 • db basisV + x 2 • db basisPhi := by
    nth_rw 1 [basis_expansion x]
    simp
  have hy : db y = y 0 • db basisU + y 1 • db basisV + y 2 • db basisPhi := by
    nth_rw 1 [basis_expansion y]
    simp
  simp [exteriorOf, hx, hy, curlOf, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

noncomputable def curl (B : Vec3 ℝ → Vec3 ℝ) (a : Vec3 ℝ) : Vec3 ℝ :=
  curlOf ![fderiv ℝ B a basisU, fderiv ℝ B a basisV, fderiv ℝ B a basisPhi]

noncomputable def divergence (B : Vec3 ℝ → Vec3 ℝ) (a : Vec3 ℝ) : ℝ :=
  fderiv ℝ B a basisU 0 + fderiv ℝ B a basisV 1 + fderiv ℝ B a basisPhi 2

noncomputable def gradient (p : Vec3 ℝ → ℝ) (a : Vec3 ℝ) : Vec3 ℝ :=
  ![fderiv ℝ p a basisU, fderiv ℝ p a basisV, fderiv ℝ p a basisPhi]

/-- The pointwise physical equations. The regularity and domain of a field family
are additional hypotheses when using these equations. -/
def MagnetohydrostaticAt (B : Vec3 ℝ → Vec3 ℝ) (p : Vec3 ℝ → ℝ) (a : Vec3 ℝ) : Prop :=
  divergence B a = 0 ∧ curl B a ⨯₃ B a = gradient p a

theorem gradient_dot (p : Vec3 ℝ → ℝ) (a x : Vec3 ℝ) :
    gradient p a ⬝ᵥ x = fderiv ℝ p a x := by
  have hx : fderiv ℝ p a x =
      x 0 * fderiv ℝ p a basisU + x 1 * fderiv ℝ p a basisV +
        x 2 * fderiv ℝ p a basisPhi := by
    nth_rw 1 [basis_expansion x]
    simp
  rw [hx]
  simp [gradient, dotProduct, Fin.sum_univ_three]
  ring

theorem forceBalance_exterior {B : Vec3 ℝ → Vec3 ℝ} {p : Vec3 ℝ → ℝ} {a : Vec3 ℝ}
    (h : MagnetohydrostaticAt B p a) (y : Vec3 ℝ) :
    exteriorOf (fderiv ℝ B a).toLinearMap (B a) y = fderiv ℝ p a y := by
  rw [exteriorOf_eq_curl_cross]
  change (curl B a ⨯₃ B a) ⬝ᵥ y = _
  rw [h.2, gradient_dot]

end GarrenBoozer.Geometry
