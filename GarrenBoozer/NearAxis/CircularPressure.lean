import GarrenBoozer.NearAxis.JetOrder
import GarrenBoozer.NearAxis.TransverseCurl
import Mathlib.Basic.Real.Basic

/-! The pressure branch's poloidal magnetic differential equation through
quadratic transverse order, at the normalized circular background. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

variable {K : Type*} [CommRing K]

/-- The disk vector field `−v ∂u + u ∂v`. -/
def angularDerivative (p : DiskPolynomial K) : DiskPolynomial K :=
  uPoly * pderiv 1 p - vPoly * pderiv 0 p

theorem angularDerivative_linear (a b : K) :
    angularDerivative (C a * uPoly + C b * vPoly) = C b * uPoly - C a * vPoly := by
  simp [angularDerivative, pderiv_X]
  ring

theorem angularDerivative_quadratic (a b c : K) :
    angularDerivative (C a * uPoly ^ 2 + C b * uPoly * vPoly + C c * vPoly ^ 2) =
      C b * (uPoly ^ 2 - vPoly ^ 2) + C (2 * (c - a)) * uPoly * vPoly := by
  simp [angularDerivative, pderiv_X, map_mul, map_sub, map_ofNat]
  ring

theorem angularPrimitive_linear {F : Type*} [Field F] (U V w : F) (hw : w ≠ 0) :
    C w * angularDerivative (C (-V / w) * uPoly + C (U / w) * vPoly) = C U * uPoly + C V * vPoly := by
  rw [angularDerivative_linear, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  have hu : w * (U / w) = U := by field_simp
  have hv : w * (-V / w) = -V := by field_simp
  rw [hu, hv, map_neg]
  ring

theorem angularPrimitive_quadratic {F : Type*} [Field F] (A B w : F) (hw : w ≠ 0)
    (h4 : (4 : F) ≠ 0) :
    C w * angularDerivative
        (C (-B / (4 * w)) * uPoly ^ 2 + C (A / w) * uPoly * vPoly + C (B / (4 * w)) * vPoly ^ 2) =
      C A * (uPoly ^ 2 - vPoly ^ 2) + C B * uPoly * vPoly := by
  rw [angularDerivative_quadratic, mul_add, ← mul_assoc, ← map_mul,
    ← mul_assoc, ← mul_assoc, ← map_mul]
  have ha : w * (A / w) = A := by field_simp
  have hb : w * (2 * (B / (4 * w) - -B / (4 * w))) = B := by
    field_simp [h4, hw]
    ring
  rw [ha, hb]

/-- Quadratic expansion for `T = H/b²`, with `b₁`, `b₂` and `H₂` given
separately. The difference in the product starts in transverse degree 3. -/
theorem normalized_strengthInverseSquare (b₁ b₂ H₂ : DiskPolynomial K)
    (h₁ : VanishesBelow 1 b₁) (h₂ : VanishesBelow 2 b₂) (hH : VanishesBelow 2 H₂) :
    JetEq 2 ((1 + b₁ + b₂) ^ 2 * (1 - 2 * b₁ + (3 * b₁ ^ 2 - 2 * b₂ + H₂))) (1 + H₂) := by
  let s := b₁ + b₂
  have hs := h₁.add (h₂.mono (by decide : 1 ≤ 2))
  have hcube : VanishesBelow 3 (s * s * s) := (hs.mul hs).mul hs
  have hterm₁ : VanishesBelow 3 (s * s * s * (4 + 3 * s) * (1 + H₂)) :=
    (hcube.mul (vanishesBelow_zero _)).mul (vanishesBelow_zero _)
  have hterm₂a : VanishesBelow 3 (-3 * b₂ * (2 * b₁ + b₂)) := by
    have h : VanishesBelow 1 (2 * b₁ + b₂) :=
      ((vanishesBelow_zero _).mul h₁).add (h₂.mono (by decide : 1 ≤ 2))
    exact ((vanishesBelow_zero _).mul h₂).mul h
  have hterm₂b : VanishesBelow 3 (s * (2 - 3 * s) * H₂) :=
    (hs.mul (vanishesBelow_zero _)).mul hH
  have hterm₂ : VanishesBelow 3 ((1 + s) ^ 2 * (-3 * b₂ * (2 * b₁ + b₂) + s * (2 - 3 * s) * H₂)) :=
    (vanishesBelow_zero _).mul (hterm₂a.add hterm₂b)
  have hEq : (1 + b₁ + b₂) ^ 2 * (1 - 2 * b₁ + (3 * b₁ ^ 2 - 2 * b₂ + H₂)) - (1 + H₂) =
      s * s * s * (4 + 3 * s) * (1 + H₂) +
        (1 + s) ^ 2 * (-3 * b₂ * (2 * b₁ + b₂) + s * (2 - 3 * s) * H₂) := by
    dsimp [s]
    ring
  intro d hd
  have he := (hterm₁.add hterm₂) d (by omega)
  rw [← hEq, coeff_sub] at he
  exact sub_eq_zero.mp he

/-- Solving the scalar mean equations of `M` gives the two normalized circular
flux-profile coefficients. The quadratic trace of `T` has mean
`G₂ + w I₂ + (3/2)a² − 2 B₂₀`. -/
theorem circularFluxProfiles (G₂ G₄ w I₂ I₄ p₂ p₄ ι₂ a B₂₀ : ℝ)
    (h₀ : G₂ + w * I₂ + p₂ = 0)
    (h₂ : 4 * G₄ + 4 * w * I₄ + 2 * I₂ * ι₂ + 4 * p₄ +
      2 * p₂ * (G₂ + w * I₂ + 3 * a ^ 2 / 2 - 2 * B₂₀) = 0) :
    G₂ = -w * I₂ - p₂ ∧
      G₄ = -I₂ * ι₂ / 2 - 3 * a ^ 2 * p₂ / 4 + B₂₀ * p₂ - w * I₄ - p₄ + p₂ ^ 2 / 2 := by
  constructor
  · linear_combination h₀
  · linear_combination h₂ / 4 - p₂ / 2 * h₀

end

end GarrenBoozer.NearAxis
