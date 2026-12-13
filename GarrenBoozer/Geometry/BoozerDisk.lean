import GarrenBoozer.Geometry.MHD
import Mathlib.Tactic.FieldSimp

/-! Pointwise pullback identities away from the axis. The hypotheses here are the
Boozer vector and form representations, before any Taylor coefficient extraction. -/

namespace GarrenBoozer.Geometry

open Matrix

structure DiskCoordinates (K : Type*) where
  u : K
  v : K
  B₀ : K
  iota : K
  helicity : K
  I : K
  Gcov : K
  beta : K
  b : K

namespace DiskCoordinates

variable {K : Type*} [Field K] (c : DiskCoordinates K)

def q : K := c.u ^ 2 + c.v ^ 2
def H : K := c.Gcov + c.iota * c.I
def T : K := c.H / c.b ^ 2

/-- The coordinate vector generating the field-line tangent. -/
def direction : Vec3 K := ![-(c.iota - c.helicity) * c.v, (c.iota - c.helicity) * c.u, 1]

def dpsi (x : Vec3 K) : K := c.B₀ * (c.u * x 0 + c.v * x 1)
def dchi (x : Vec3 K) : K := (-c.v * x 0 + c.u * x 1) / c.q
def dtheta (x : Vec3 K) : K := c.dchi x + c.helicity * x 2

def covector (x : Vec3 K) : K := c.I * c.dtheta x + c.Gcov * x 2 + c.beta * c.dpsi x

def flux (x y : Vec3 K) : K :=
  c.dpsi x * (c.dtheta y - c.iota * y 2) - c.dpsi y * (c.dtheta x - c.iota * x 2)

/-- Exterior derivative of the Boozer covariant form at a point off the axis.
The three terms are `dI ∧ dθ`, `dGcov ∧ dφ` and `dβ ∧ dψ`. -/
def exterior (Iψ Gψ : K) (dβ : Vec3 K →ₗ[K] K) (x y : Vec3 K) : K :=
  Iψ * (c.dpsi x * c.dtheta y - c.dpsi y * c.dtheta x) +
    Gψ * (c.dpsi x * y 2 - c.dpsi y * x 2) +
    (dβ x * c.dpsi y - dβ y * c.dpsi x)

theorem dpsi_direction : c.dpsi c.direction = 0 := by
  unfold dpsi
  have : c.u * c.direction 0 + c.v * c.direction 1 = 0 := by
    simp [direction]
    ring
  rw [this, mul_zero]

theorem dtheta_direction (hq : c.q ≠ 0) : c.dtheta c.direction = c.iota := by
  simp [dtheta, dchi, direction]
  field_simp [hq]
  unfold q
  ring

theorem covector_direction (hq : c.q ≠ 0) : c.covector c.direction = c.H := by
  rw [covector, c.dtheta_direction hq, c.dpsi_direction]
  simp [direction, H]
  ring

theorem covector_u : c.covector basisU = c.B₀ * c.beta * c.u - c.I * c.v / c.q := by
  simp [covector, dtheta, dchi, dpsi, basisU, div_eq_mul_inv]
  ring

theorem covector_v : c.covector basisV = c.B₀ * c.beta * c.v + c.I * c.u / c.q := by
  simp [covector, dtheta, dchi, dpsi, basisV, div_eq_mul_inv]
  ring

theorem flux_uv (hq : c.q ≠ 0) : c.flux basisU basisV = c.B₀ := by
  simp [flux, dpsi, dtheta, dchi, basisU, basisV]
  field_simp [hq]
  unfold q
  ring

theorem exterior_direction (hq : c.q ≠ 0) (Iψ Gψ : K) (dβ : Vec3 K →ₗ[K] K)
    (y : Vec3 K) :
    c.exterior Iψ Gψ dβ c.direction y =
      (dβ c.direction - Gψ - c.iota * Iψ) * c.dpsi y := by
  rw [exterior, c.dpsi_direction, c.dtheta_direction hq]
  simp [direction]
  ring

theorem exterior_smul (Iψ Gψ : K) (dβ : Vec3 K →ₗ[K] K) (f : K) (x y : Vec3 K) :
    c.exterior Iψ Gψ dβ (f • x) y = f * c.exterior Iψ Gψ dβ x y := by
  simp [exterior, dpsi, dtheta, dchi, div_eq_mul_inv]
  ring

/-- Eq. (7), row `M`, from the coordinate force law and the Boozer representations.
The derivative `dβ c.direction` is the field-line derivative, rather than
the derivative in the toroidal coordinate at fixed disk coordinates. -/
theorem magneticDifferentialEquation (hq : c.q ≠ 0) (hB₀ : c.B₀ ≠ 0) (hT : c.T ≠ 0)
    (Iψ Gψ pψ : K) (dβ : Vec3 K →ₗ[K] K)
    (hforce : ∀ y, c.exterior Iψ Gψ dβ (c.T⁻¹ • c.direction) y = pψ * c.dpsi y) :
    dβ c.direction - Gψ - c.iota * Iψ - pψ * c.T = 0 := by
  let y : Vec3 K := ![c.u, c.v, 0]
  have hy : c.dpsi y = c.B₀ * c.q := by
    unfold dpsi
    congr 1
    simp [y, q, pow_two]
  have hy0 : c.dpsi y ≠ 0 := by rw [hy]; exact mul_ne_zero hB₀ hq
  have h := hforce y
  rw [c.exterior_smul, c.exterior_direction hq, ← mul_assoc] at h
  have h := mul_right_cancel₀ hy0 h
  have ht := congrArg (c.T * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ hT, one_mul, mul_comm c.T pψ] at ht
  exact sub_eq_zero.mpr ht

end DiskCoordinates

structure TangentFrame (K : Type*) where
  eU : Vec3 K
  eV : Vec3 K
  ePhi : Vec3 K

namespace TangentFrame

variable {K : Type*} [Field K] (e : TangentFrame K) (c : DiskCoordinates K)

def lift (x : Vec3 K) : Vec3 K := x 0 • e.eU + x 1 • e.eV + x 2 • e.ePhi
def D : Vec3 K := e.lift c.direction

/-- The oriented Euclidean volume on the coordinate vector triple. -/
def jacobian : K := (e.eU ⨯₃ e.eV) ⬝ᵥ e.ePhi

theorem direction_volume : (e.eU ⨯₃ e.eV) ⬝ᵥ e.D c = e.jacobian := by
  simp [D, lift, DiskCoordinates.direction, jacobian, dotProduct, cross_apply, Fin.sum_univ_three]
  ring

/-- Eq. (7), rows `J`, `S`, `A`, `C`, from the three pointwise representations
in Eq. (6). `hflux` uses the cyclic orientation `(eU,eV,B)`. -/
theorem algebraicResiduals (hq : c.q ≠ 0) (B : Vec3 K)
    (hcontra : e.D c = c.T • B)
    (hcov : ∀ x, B ⬝ᵥ e.lift x = c.covector x)
    (hflux : ∀ x y, (e.lift x ⨯₃ e.lift y) ⬝ᵥ B = c.flux x y) :
    e.jacobian = c.B₀ * c.T ∧
      e.D c ⬝ᵥ e.D c = (c.H / c.b) ^ 2 ∧
      e.D c ⬝ᵥ e.eU = c.T * (c.B₀ * c.beta * c.u - c.I * c.v / c.q) ∧
      e.D c ⬝ᵥ e.eV = c.T * (c.B₀ * c.beta * c.v + c.I * c.u / c.q) := by
  have hu : e.lift basisU = e.eU := by simp [lift, basisU]
  have hv : e.lift basisV = e.eV := by simp [lift, basisV]
  have hf := hflux basisU basisV
  rw [hu, hv, c.flux_uv hq] at hf
  have hc := hcov c.direction
  rw [c.covector_direction hq] at hc
  have hau := hcov basisU
  rw [hu, c.covector_u] at hau
  have hav := hcov basisV
  rw [hv, c.covector_v] at hav
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e.direction_volume c, hcontra, dotProduct_smul, hf, smul_eq_mul, mul_comm]
  · change B ⬝ᵥ e.D c = c.H at hc
    nth_rw 1 [hcontra]
    rw [smul_dotProduct, hc, DiskCoordinates.T, div_pow]
    ring
  · rw [hcontra, smul_dotProduct, hau, smul_eq_mul]
  · rw [hcontra, smul_dotProduct, hav, smul_eq_mul]

end TangentFrame

end GarrenBoozer.Geometry
