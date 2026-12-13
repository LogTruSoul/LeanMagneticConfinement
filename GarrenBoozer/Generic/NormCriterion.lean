import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Determinant

namespace GarrenBoozer.Generic

open Polynomial

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Left multiplication in the quotient algebra, as used by its norm. -/
def mulEnd (x : A) : A →ₗ[K] A where
  toFun y := x*y
  map_add' := mul_add x
  map_smul' := by intro r y; exact mul_smul_comm r x y

theorem isUnit_of_mulEnd_det_ne_zero [Module.Finite K A] (x : A)
    (hx : (mulEnd (K := K) x).det ≠ 0) : IsUnit x := by
  let f : A →ₗ[K] A := mulEnd x
  have hunit : IsUnit f := (LinearMap.isUnit_iff_isUnit_det f).mpr (isUnit_iff_ne_zero.mpr hx)
  obtain ⟨u,hu⟩ := hunit
  let y : A := (↑(u⁻¹) : A →ₗ[K] A) 1
  have hxy : x*y = 1 := by
    have he : (↑u : A →ₗ[K] A) * (↑(u⁻¹) : A →ₗ[K] A) = 1 := by simp
    have h := congrArg (fun g : A →ₗ[K] A => g (1 : A)) he
    rw [hu] at h
    exact h
  exact isUnit_iff_exists_inv.mpr ⟨y,hxy⟩

/-- A nonzero quotient norm rules out the simultaneous vanishing of the
two remainder classes at every root in any target field. -/
theorem quotient_norm_excludes_common_zero {S : Type*} [Field S]
    (p : K[X]) [Module.Finite K (AdjoinRoot p)] (f q : AdjoinRoot p)
    (h : (mulEnd (K := K) (f+q)).det ≠ 0)
    (ι : K →+* S) (d : S) (hd : p.eval₂ ι d = 0)
    (hf : AdjoinRoot.lift ι d hd f = 0) :
    AdjoinRoot.lift ι d hd q ≠ 0 := by
  let ev : AdjoinRoot p →+* S := AdjoinRoot.lift ι d hd
  have hn := ((isUnit_of_mulEnd_det_ne_zero (K := K) _ h).map ev).ne_zero
  rwa [map_add, show ev f = 0 from hf, zero_add] at hn

end GarrenBoozer.Generic
