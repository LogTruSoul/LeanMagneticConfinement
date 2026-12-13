import GarrenBoozer.NearAxis.PressureParticular
import GarrenBoozer.NearAxis.DiskRay
import GarrenBoozer.NearAxis.AmplitudeJet

/-! Necessity of the two angular mean equations at the normalized
circular background. The trace kills the quadratic angular derivative;
the remaining coefficient equations determine the nonconstant beta jet. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def normalizedPressureResidual (a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ : K)
    (β : DiskPolynomial K) : DiskPolynomial K :=
  let q := uPoly^2+vPoly^2
  let h := G₂+w*I₂
  let T := 1-2*(C a*uPoly) +
    (3*(C a*uPoly)^2-2*(C (B₂₀+c)*uPoly^2+C (2*s)*uPoly*vPoly+C (B₂₀-c)*vPoly^2) + C h*q)
  let profiles := C (2*h)+C (4*G₄+4*w*I₄+2*I₂*ι₂)*q
  C w*angularDerivative β - profiles - (C (2*p)+C (4*p₄)*q)*T

theorem normalizedPressure_mean_necessary (a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ : K)
    (b₀ bᵤ bᵥ bᵤᵤ bᵤᵥ bᵥᵥ : K)
    (hM : JetEq 2 (normalizedPressureResidual a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀
      (C b₀ + (C bᵤ*uPoly + C bᵥ*vPoly) + (C bᵤᵤ*uPoly^2+C bᵤᵥ*uPoly*vPoly+C bᵥᵥ*vPoly^2))) 0) :
    G₂+w*I₂+p = 0 ∧ 4*G₄+4*w*I₄+2*I₂*ι₂+4*p₄ +
      2*p*(G₂+w*I₂+3*a^2/2-2*B₂₀) = 0 := by
  let β : DiskPolynomial K :=
    C b₀ + (C bᵤ*uPoly + C bᵥ*vPoly) + (C bᵤᵤ*uPoly^2+C bᵤᵥ*uPoly*vPoly+C bᵥᵥ*vPoly^2)
  let M := normalizedPressureResidual a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ β
  have hVan : VanishesBelow 3 M := by
    intro d hd
    simpa using hM d (by omega)
  have hCoeff (v : Fin 2 → K) (k : ℕ) (hk : k < 3) : (diskRayHom v M).coeff k = 0 := by
    rw [diskRayHom_coefficient, hVan.homogeneousComponent_eq_zero hk, map_zero]
  have hβ : angularDerivative β = (C bᵥ*uPoly-C bᵤ*vPoly) +
      (C bᵤᵥ*(uPoly^2-vPoly^2)+C (2*(bᵥᵥ-bᵤᵤ))*uPoly*vPoly) := by
    simp [β, angularDerivative, pderiv_X, map_mul, map_sub, map_ofNat]
    ring
  have hconst := hCoeff ![0, 0] 0 (by decide)
  have hU := hCoeff ![1, 0] 2 (by decide)
  have hV := hCoeff ![0, 1] 2 (by decide)
  simp [M, normalizedPressureResidual, hβ, diskRayHom, uPoly, vPoly,
    coeff_two_product, coeff_one_product, pow_two] at hconst hU hV
  have hOne : AddMonoidAlgebra.coeff (1 : Polynomial K) 2 = 0 := by
    change (1 : Polynomial K).coeff 2 = 0
    rw [Polynomial.coeff_one]
    rfl
  norm_num [Polynomial.coeff_X, hOne] at hU hV
  constructor
  · linear_combination -hconst / 2
  · linear_combination -(hU+hV)/2

end

end GarrenBoozer.NearAxis
