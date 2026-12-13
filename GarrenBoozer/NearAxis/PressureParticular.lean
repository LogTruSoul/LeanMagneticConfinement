import GarrenBoozer.NearAxis.CircularPressure
import Mathlib.Tactic.FieldSimp

/-! Axisymmetric particular solution of the circular pressure equation
through order two, with both flux-mean coefficients left free. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

private def radialSquare : DiskPolynomial K := uPoly^2 + vPoly^2

private theorem angularDerivative_add (p q : DiskPolynomial K) :
    angularDerivative (p+q) = angularDerivative p + angularDerivative q := by
  simp [angularDerivative, mul_add]
  ring

private theorem angularDerivative_flux (z q : K) :
    angularDerivative (C z + C q * radialSquare) = 0 := by
  simp [angularDerivative, radialSquare, pderiv_X, mul_add]
  ring

/-- Particular Taylor polynomial for the normalized branch at the circle.
The poloidal strength terms are a u + (B₂₀+c)u² + 2s uv + (B₂₀-c)v². -/
def pressureBetaParticular (a c s p w mean₀ mean₂ : K) : DiskPolynomial K :=
  (C mean₀ + C mean₂ * radialSquare) +
    (C 0 * uPoly + C ((-4*a*p)/w) * vPoly) +
    (C ((2*p*s)/w) * uPoly^2 + C (p*(3*a^2-4*c)/w) * uPoly * vPoly +
      C ((-2*p*s)/w) * vPoly^2)

/-- Exact polynomial forcing for the selected solution, independently of its flux mean. -/
theorem pressureBetaParticular_equation (a c s p w mean₀ mean₂ : K) (hw : w ≠ 0) :
    C w * angularDerivative (pressureBetaParticular a c s p w mean₀ mean₂) =
      C (-4*a*p) * uPoly + C (p*(3*a^2-4*c)) * (uPoly^2-vPoly^2) +
        C (-8*p*s) * uPoly*vPoly := by
  rw [pressureBetaParticular, angularDerivative_add, angularDerivative_add,
    angularDerivative_flux, zero_add, mul_add, angularDerivative_linear,
    angularDerivative_quadratic]
  simp only [map_zero, zero_mul, sub_zero, mul_add, ← mul_assoc, ← map_mul]
  have h₁ : w * (-4*a*p/w) = -4*a*p := by field_simp
  have h₂ : w * (p*(3*a^2-4*c)/w) = p*(3*a^2-4*c) := by field_simp
  have h₃ : w * 2 * (-2*p*s/w - 2*p*s/w) = -8*p*s := by
    field_simp
    ring
  rw [h₁, h₂, h₃]
  ring

/-- Decomposition of the normalized quadratic H/b² Taylor polynomial
into its rotational average and its nonconstant poloidal harmonics. -/
theorem pressureT₂_angular_split [CharZero K] (a c s B₂₀ h : K) :
    (1 - 2 * (C a * uPoly) +
      (3 * (C a * uPoly)^2 -
        2 * (C (B₂₀+c)*uPoly^2 + C (2*s)*uPoly*vPoly + C (B₂₀-c)*vPoly^2) +
        C h * radialSquare)) =
      1 + C (-2*a)*uPoly + C (h+3*a^2/2-2*B₂₀) * radialSquare +
        C (3*a^2/2-2*c) * (uPoly^2-vPoly^2) + C (-4*s)*uPoly*vPoly := by
  have hhalf : 2 * (3 * a^2 / 2) = 3*a^2 := by field_simp
  have hhalf' := congrArg (C (σ := Fin 2)) hhalf
  simp only [map_mul, map_ofNat, map_pow] at hhalf'
  simp only [radialSquare, map_add, map_sub, map_mul, map_neg, map_ofNat]
  linear_combination - (uPoly^2) * hhalf'

/-- The magnetic differential equation at the circular background. The
zero and trace rows are the two flux-profile equations. The remaining
three coefficients are satisfied by the particular solution. -/
theorem pressure_mde_particular [CharZero K]
    (a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ mean₀ mean₂ : K) (hw : w ≠ 0)
    (h₀ : G₂ + w*I₂ + p = 0)
    (h₂ : 4*G₄ + 4*w*I₄ + 2*I₂*ι₂ + 4*p₄ +
      2*p*(G₂+w*I₂+3*a^2/2-2*B₂₀) = 0) :
    let q : DiskPolynomial K := radialSquare
    let h := G₂+w*I₂
    let T := 1-2*(C a*uPoly) +
      (3*(C a*uPoly)^2 -
        2*(C (B₂₀+c)*uPoly^2+C (2*s)*uPoly*vPoly+C (B₂₀-c)*vPoly^2) + C h*q)
    let profiles := C (2*h)+C (4*G₄+4*w*I₄+2*I₂*ι₂)*q
    JetEq 2 (C w*angularDerivative (pressureBetaParticular a c s p w mean₀ mean₂) -
      profiles - (C (2*p)+C (4*p₄)*q)*T) 0 := by
  intro q h T profiles
  let trace := h+3*a^2/2-2*B₂₀
  have htrace : 4*G₄+4*w*I₄+2*I₂*ι₂ = -4*p₄-2*p*trace := by
    dsimp [trace,h]
    linear_combination h₂
  have hc : 2*h = -(2*p) := by dsimp [h]; linear_combination 2*h₀
  let angle : DiskPolynomial K :=
    C (-2*a)*uPoly + C (3*a^2/2-2*c)*(uPoly^2-vPoly^2) + C (-4*s)*uPoly*vPoly
  have hsplit : T = 1 + C trace*q + angle := by
    rw [show T = _ from pressureT₂_angular_split a c s B₂₀ h]
    dsimp [q, trace, angle]
    ring
  have hA : C w*angularDerivative (pressureBetaParticular a c s p w mean₀ mean₂) =
      C (2*p)*angle := by
    rw [pressureBetaParticular_equation a c s p w mean₀ mean₂ hw]
    dsimp [angle]
    have hlin : 2*p*(-2*a) = -4*a*p := by ring
    have hquad : 2*p*(3*a^2/2-2*c) = p*(3*a^2-4*c) := by field_simp; ring
    have hcross : 2*p*(-4*s) = -8*p*s := by ring
    simp only [mul_add, ← mul_assoc, ← map_mul, hlin, hquad, hcross]
  have hres : C w*angularDerivative (pressureBetaParticular a c s p w mean₀ mean₂) -
      profiles - (C (2*p)+C (4*p₄)*q)*T = -(C (4*p₄)*(q*(T-1))) := by
    conv_lhs =>
      rw [hA, show profiles = _ from congrArg₂
        (fun h j : K => C h + C j*q) hc htrace]
    rw [hsplit]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    ring
  have hq : VanishesBelow 2 q := by
    apply vanishesBelow_of_homogeneous
    exact ((isHomogeneous_X (R := K) (0 : Fin 2)).pow 2).add
      ((isHomogeneous_X (R := K) (1 : Fin 2)).pow 2)
  have hT : VanishesBelow 1 (T-1) := by
    intro b hb
    have hz : b = 0 := (Finsupp.degree_eq_zero_iff b).mp (by omega)
    subst b
    change constantCoeff (T-1) = 0
    simp [T, q, radialSquare, uPoly, vPoly]
  rw [hres]
  intro b hb
  have hz := ((hq.mul hT).mul_left (C (4*p₄))) b (by omega)
  rw [coeff_neg, hz, neg_zero]
  rfl

end

end GarrenBoozer.NearAxis
