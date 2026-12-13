import GarrenBoozer.Vacuum.CylindricalHarmonic
import GarrenBoozer.Vacuum.ChartFamilyBounds

namespace GarrenBoozer.Vacuum

open Polynomial AddCircle MeasureTheory NearAxis
open scoped ComplexConjugate

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem modalPde_const_mul (m : ℕ) (c : ℂ) {U : ℂ[X][X]} (hU : modalPde m U) :
    modalPde m (C (C c) * U) := by
  intro j
  dsimp only
  simp only [coeff_C_mul,derivative_C_mul]
  have hj := hU j
  dsimp only at hj
  linear_combination C c * hj

/-- A real single-mode perturbation restored from the normalized potential
`U = V/(im)`. Its positive Fourier coefficient in the manuscript's
normalization is exactly `V`. -/
def restoredVacuumPotential (m : ℕ) (U : ℂ[X][X]) : ℝ → ℝ → ℝ → ℝ :=
  realCylindricalPotential m (C (C (2*((m : ℂ)*Complex.I))) * U)

/-- Restoring the real field and the manuscript's Fourier normalization
preserves the exact local cylindrical Laplace equation. -/
theorem restoredVacuumPotential_harmonic (m : ℕ) {U : ℂ[X][X]} (hU : modalPde m U)
    (r z φ : ℝ) (hr : r ≠ 0) :
    let V := restoredVacuumPotential m U
    deriv (fun R => deriv (fun R' => V R' z φ) R) r +
      deriv (fun R => V R z φ) r / r +
      deriv (fun Z => deriv (fun Z' => V r Z' φ) Z) z +
      deriv (fun θ => deriv (fun θ' => V r z θ') θ) φ / r^2 = 0 :=
  realCylindricalPotential_harmonic m _ (modalPde_const_mul m _ hU) r z φ hr

private theorem angularMode_eq_fourier (m : ℕ) (t : ℝ) :
    angularMode m t = fourier (T := 2*Real.pi) (m : ℤ) (t : AddCircle (2*Real.pi)) := by
  rw [fourier_coe_apply]
  unfold angularMode
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The real harmonic solution realizes the intended positive Fourier
coefficient, including the factor of two in the real reconstruction. -/
theorem restoredVacuumPotential_positiveMode (m : ℕ) (hm : m ≠ 0)
    (U : ℂ[X][X]) (r z : ℝ) :
    geometricAngularMode (m : ℤ) (restoredVacuumPotential m U r z) =
      (m : ℂ)*Complex.I * U.evalEval (r : ℂ) (z : ℂ) := by
  let a := (m : ℂ)*Complex.I * U.evalEval (r : ℂ) (z : ℂ)
  let f : AddCircle (2*Real.pi) → ℂ := fun φ => a * fourier (m : ℤ) φ
  let g : AddCircle (2*Real.pi) → ℂ := fun φ => conj a * fourier (-(m : ℤ)) φ
  have hEq : AddCircle.liftIco (2*Real.pi) 0
      (fun t => Complex.ofReal (restoredVacuumPotential m U r z t)) = f + g := by
    funext θ
    obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico θ
    rw [AddCircle.liftIco_zero_coe_apply ht]
    change (restoredVacuumPotential m U r z t : ℂ) = f _ + g _
    have hC : cylindricalPotential m (C (C (2*((m : ℂ)*Complex.I))) * U) r z t =
        2 * (a * angularMode m t) := by
      simp only [cylindricalPotential,evalEval_mul,evalEval_C,eval_C,a]
      ring
    rw [restoredVacuumPotential,realCylindricalPotential,hC]
    change ((2 * (a * angularMode m t)).re : ℂ) = _
    simp only [f,g,fourier_neg,← angularMode_eq_fourier]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    · ring
    · ring
  have hf : Integrable f (haarAddCircle (T := 2*Real.pi)) :=
    continuous_const.mul (map_continuous (fourier (T := 2*Real.pi) (m : ℤ))) |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f)
  have hg : Integrable g (haarAddCircle (T := 2*Real.pi)) :=
    continuous_const.mul (map_continuous (fourier (T := 2*Real.pi) (-(m : ℤ)))) |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace g)
  have hm' : (-(m : ℤ)) ≠ (m : ℤ) := by
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm
    omega
  rw [geometricAngularMode,hEq,fourierCoeff.add hf hg,Pi.add_apply]
  change fourierCoeff (fun φ => a * fourier (m : ℤ) φ) (m : ℤ) +
    fourierCoeff (fun φ => conj a * fourier (-(m : ℤ)) φ) (m : ℤ) = a
  rw [fourierCoeff.const_mul,fourierCoeff.const_mul,fourierCoeff_fourier,fourierCoeff_fourier]
  simp [hm']

/-- The negative mode of the same real potential is the conjugate
of the physical positive mode. -/
theorem restoredVacuumPotential_negativeMode (m : ℕ) (hm : m ≠ 0)
    (U : ℂ[X][X]) (r z : ℝ) :
    geometricAngularMode (-(m : ℤ)) (restoredVacuumPotential m U r z) =
      conj ((m : ℂ)*Complex.I * U.evalEval (r : ℂ) (z : ℂ)) := by
  rw [← restoredVacuumPotential_positiveMode m hm U r z]
  unfold geometricAngularMode
  apply fourierCoeff_neg_of_real
  intro θ
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico θ
  rw [AddCircle.liftIco_zero_coe_apply ht,Complex.conj_ofReal]

end
end GarrenBoozer.Vacuum
