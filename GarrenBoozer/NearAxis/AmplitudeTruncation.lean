import GarrenBoozer.NearAxis.AmplitudeJet
import Mathlib.Algebra.Ring.MinimalAxioms

/-! The constant, linear and quadratic amplitude coefficients form a ring. -/

namespace GarrenBoozer.NearAxis

open Polynomial

/-- A polynomial amplitude jet through degree two, stored as its three coefficients. -/
@[ext] structure AmplitudeTwo (R : Type*) where
  constant : R
  linear : R
  quadratic : R

namespace AmplitudeTwo

variable {R : Type*} [CommRing R]

instance : Add (AmplitudeTwo R) := ⟨fun p q ↦
  ⟨p.constant+q.constant, p.linear+q.linear, p.quadratic+q.quadratic⟩⟩
instance : Neg (AmplitudeTwo R) := ⟨fun p ↦ ⟨-p.constant, -p.linear, -p.quadratic⟩⟩
instance : Zero (AmplitudeTwo R) := ⟨⟨0, 0, 0⟩⟩
instance : One (AmplitudeTwo R) := ⟨⟨1, 0, 0⟩⟩
instance : Mul (AmplitudeTwo R) := ⟨fun p q ↦
  ⟨p.constant*q.constant, p.constant*q.linear+p.linear*q.constant,
    p.constant*q.quadratic+p.linear*q.linear+p.quadratic*q.constant⟩⟩

@[simp] theorem constant_zero : (0 : AmplitudeTwo R).constant = 0 := rfl
@[simp] theorem linear_zero : (0 : AmplitudeTwo R).linear = 0 := rfl
@[simp] theorem quadratic_zero : (0 : AmplitudeTwo R).quadratic = 0 := rfl
@[simp] theorem constant_one : (1 : AmplitudeTwo R).constant = 1 := rfl
@[simp] theorem linear_one : (1 : AmplitudeTwo R).linear = 0 := rfl
@[simp] theorem quadratic_one : (1 : AmplitudeTwo R).quadratic = 0 := rfl

@[simp] theorem constant_add (p q : AmplitudeTwo R) : (p+q).constant = p.constant+q.constant := rfl
@[simp] theorem linear_add (p q : AmplitudeTwo R) : (p+q).linear = p.linear+q.linear := rfl
@[simp] theorem quadratic_add (p q : AmplitudeTwo R) : (p+q).quadratic = p.quadratic+q.quadratic := rfl

@[simp] theorem constant_neg (p : AmplitudeTwo R) : (-p).constant = -p.constant := rfl
@[simp] theorem linear_neg (p : AmplitudeTwo R) : (-p).linear = -p.linear := rfl
@[simp] theorem quadratic_neg (p : AmplitudeTwo R) : (-p).quadratic = -p.quadratic := rfl

@[simp] theorem constant_mul (p q : AmplitudeTwo R) : (p*q).constant = p.constant*q.constant := rfl
@[simp] theorem linear_mul (p q : AmplitudeTwo R) :
    (p*q).linear = p.constant*q.linear+p.linear*q.constant := rfl
@[simp] theorem quadratic_mul (p q : AmplitudeTwo R) :
    (p*q).quadratic = p.constant*q.quadratic+p.linear*q.linear+p.quadratic*q.constant := rfl

instance : CommRing (AmplitudeTwo R) :=
  CommRing.ofMinimalAxioms
    (by intros; ext <;> simp [add_assoc])
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
    (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp)
    (by intros; ext <;> simp <;> ring)

@[simp] theorem constant_sub (p q : AmplitudeTwo R) : (p-q).constant = p.constant-q.constant := by
  simp [sub_eq_add_neg]
@[simp] theorem linear_sub (p q : AmplitudeTwo R) : (p-q).linear = p.linear-q.linear := by
  simp [sub_eq_add_neg]
@[simp] theorem quadratic_sub (p q : AmplitudeTwo R) : (p-q).quadratic = p.quadratic-q.quadratic := by
  simp [sub_eq_add_neg]

/-- Constants inside the truncated amplitude ring. -/
def scalar : R →+* AmplitudeTwo R where
  toFun a := ⟨a, 0, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp

@[simp] theorem constant_scalar (r : R) : (scalar r).constant = r := rfl
@[simp] theorem linear_scalar (r : R) : (scalar r).linear = 0 := rfl
@[simp] theorem quadratic_scalar (r : R) : (scalar r).quadratic = 0 := rfl

@[simp] theorem constant_natCast (n : ℕ) : (n : AmplitudeTwo R).constant = n := by
  rw [← map_natCast scalar, constant_scalar]
@[simp] theorem linear_natCast (n : ℕ) : (n : AmplitudeTwo R).linear = 0 := by
  rw [← map_natCast scalar, linear_scalar]
@[simp] theorem quadratic_natCast (n : ℕ) : (n : AmplitudeTwo R).quadratic = 0 := by
  rw [← map_natCast scalar, quadratic_scalar]

/-- The ring homomorphism selecting the three lowest amplitude coefficients. -/
def truncate : R[X] →+* AmplitudeTwo R where
  toFun p := ⟨p.coeff 0, p.coeff 1, p.coeff 2⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply AmplitudeTwo.ext
    · change (1 : R[X]).coeff 0 = 1
      simp
    · change (1 : R[X]).coeff 1 = 0
      norm_num [Polynomial.coeff_one]
    · change (1 : R[X]).coeff 2 = 0
      norm_num [Polynomial.coeff_one]
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by
    ext <;> simp [mul_coeff_zero, coeff_one_product, coeff_two_product]

@[simp] theorem constant_truncate (p : R[X]) : (truncate p).constant = p.coeff 0 := rfl
@[simp] theorem linear_truncate (p : R[X]) : (truncate p).linear = p.coeff 1 := rfl
@[simp] theorem quadratic_truncate (p : R[X]) : (truncate p).quadratic = p.coeff 2 := rfl

/-- Toroidal differentiation retaining the harmonic multipliers `d` and `2d`. -/
def angle (d : R) (p : AmplitudeTwo R) : AmplitudeTwo R :=
  ⟨0, d*p.linear, (2*d)*p.quadratic⟩

/-- Toroidal differentiation commutes with truncation, since the formal
amplitude derivative multiplies coefficients without lowering their degree. -/
theorem truncate_modeDerivative (d : R) (p : R[X]) :
    truncate (modeDerivative d p) = angle d (truncate p) := by
  ext <;> simp [angle, coeff_modeDerivative]

end AmplitudeTwo
end GarrenBoozer.NearAxis
