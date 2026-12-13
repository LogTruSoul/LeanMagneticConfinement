import GarrenBoozer.Vacuum.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace GarrenBoozer.Vacuum

open Real intervalIntegral

noncomputable section

local notation "T" => (2 * Real.pi)

private theorem c2 : (∫ t in 0..T, cos t ^ 2) = π := by
  rw [integral_cos_sq]
  simp

private theorem s2 : (∫ t in 0..T, sin t ^ 2) = π := by
  rw [integral_sin_sq]
  simp

private theorem c4 : (∫ t in 0..T, cos t ^ 4) = 3*π/4 := by
  change (∫ t in 0..T, cos t ^ (2 + 2 : ℕ)) = 3*π/4
  rw [integral_cos_pow, c2]
  norm_num [sin_two_pi]
  ring

private theorem c6 : (∫ t in 0..T, cos t ^ 6) = 5*π/8 := by
  change (∫ t in 0..T, cos t ^ (4 + 2 : ℕ)) = 5*π/8
  rw [integral_cos_pow, c4]
  norm_num [sin_two_pi]
  ring

private theorem s4 : (∫ t in 0..T, sin t ^ 4) = 3*π/4 := by
  change (∫ t in 0..T, sin t ^ (2 + 2 : ℕ)) = 3*π/4
  rw [integral_sin_pow, s2]
  norm_num [sin_two_pi]
  ring

private theorem s6 : (∫ t in 0..T, sin t ^ 6) = 5*π/8 := by
  change (∫ t in 0..T, sin t ^ (4 + 2 : ℕ)) = 5*π/8
  rw [integral_sin_pow, s4]
  norm_num [sin_two_pi]
  ring

private theorem oddMoment (i j : ℕ) :
    (∫ t in 0..T, sin t ^ (2*i+1) * cos t ^ j) = 0 := by
  rw [integral_sin_pow_odd_mul_cos_pow]
  simp

private theorem mixedCos (n : ℕ) :
    (∫ t in 0..T, sin t ^ 2 * cos t ^ n) =
      (∫ t in 0..T, cos t ^ n) - (∫ t in 0..T, cos t ^ (n+2)) := by
  rw [← integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply integral_congr
  intro t _
  dsimp
  rw [sin_sq, pow_add]
  ring

private theorem mixedSin (n : ℕ) :
    (∫ t in 0..T, sin t ^ n * cos t ^ 2) =
      (∫ t in 0..T, sin t ^ n) - (∫ t in 0..T, sin t ^ (n+2)) := by
  rw [← integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply integral_congr
  intro t _
  dsimp
  rw [cos_sq', pow_add]
  ring

private theorem moment22 :
    (∫ t in 0..T, sin t ^ 2 * cos t ^ 2) = π/4 := by
  rw [mixedCos, c2, show 2+2 = 4 by decide, c4]
  ring

private theorem moment24 :
    (∫ t in 0..T, sin t ^ 2 * cos t ^ 4) = π/8 := by
  rw [mixedCos, c4, show 4+2 = 6 by decide, c6]
  ring

private theorem moment42 :
    (∫ t in 0..T, sin t ^ 4 * cos t ^ 2) = π/8 := by
  rw [mixedSin, s4, show 4+2 = 6 by decide, s6]
  ring

private theorem square_integral₂ (a b c : ℝ) :
    (∫ t in 0..T, (a*cos t^2 + b*cos t*sin t + c*sin t^2)^2) = T*energy₂ a b c := by
  calc
    _ = ∫ t in 0..T, a^2*cos t^4 + (2*a*b)*(sin t*cos t^3) +
          (b^2+2*a*c)*(sin t^2*cos t^2) + (2*b*c)*(sin t^3*cos t) + c^2*sin t^4 := by
      apply integral_congr
      intro t _
      ring
    _ = _ := by
      repeat rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [integral_const_mul, c4, s4, moment22,
        show (∫ t in 0..T, sin t * cos t ^ 3) = 0 by simpa using oddMoment 0 3,
        show (∫ t in 0..T, sin t ^ 3 * cos t) = 0 by simpa using oddMoment 1 1]
      unfold energy₂
      ring

private theorem square_integral₃ (a b c d : ℝ) :
    (∫ t in 0..T, (a*cos t^3 + b*cos t^2*sin t + c*cos t*sin t^2 + d*sin t^3)^2) =
      T*energy₃ a b c d := by
  calc
    _ = ∫ t in 0..T, a^2*cos t^6 + (2*a*b)*(sin t*cos t^5) +
          (b^2+2*a*c)*(sin t^2*cos t^4) + (2*a*d+2*b*c)*(sin t^3*cos t^3) +
          (c^2+2*b*d)*(sin t^4*cos t^2) + (2*c*d)*(sin t^5*cos t) + d^2*sin t^6 := by
      apply integral_congr
      intro t _
      ring
    _ = _ := by
      repeat rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [integral_const_mul, c6, s6, moment24, moment42,
        show (∫ t in 0..T, sin t * cos t ^ 5) = 0 by simpa using oddMoment 0 5,
        show (∫ t in 0..T, sin t ^ 3 * cos t ^ 3) = 0 by simpa using oddMoment 1 3,
        show (∫ t in 0..T, sin t ^ 5 * cos t) = 0 by simpa using oddMoment 2 1]
      unfold energy₃
      ring

/-- The manuscript's squared poloidal RMS in the circular meridional metric. -/
def rmsSq (g : ℝ → ℂ) : ℝ :=
  (∫ t in 0..T, Complex.normSq (g t)) / T

def quadraticTrace (g : Jets ℂ) (t : ℝ) : ℂ :=
  g.g20 * ↑(cos t^2) + g.g11 * ↑(cos t*sin t) + g.g02 * ↑(sin t^2)

def cubicTrace (g : Jets ℂ) (t : ℝ) : ℂ :=
  g.g30 * ↑(cos t^3) + g.g21 * ↑(cos t^2*sin t) +
    g.g12 * ↑(cos t*sin t^2) + g.g03 * ↑(sin t^3)

theorem quadratic_rms (g : Jets ℂ) : rmsSq (quadraticTrace g) = quadraticSq g := by
  unfold rmsSq quadraticTrace quadraticSq
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
  simp only [← sq, ← mul_assoc]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), square_integral₂, square_integral₂]
  rw [← mul_add, mul_div_cancel_left₀ _ two_pi_pos.ne']

/-- This also gives the pressure-branch cubic Gram form in eq. (pressure-response). -/
theorem cubic_rms (g : Jets ℂ) : rmsSq (cubicTrace g) = cubicSq g := by
  unfold rmsSq cubicTrace cubicSq
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
  simp only [← sq, ← mul_assoc]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), square_integral₃, square_integral₃]
  rw [← mul_add, mul_div_cancel_left₀ _ two_pi_pos.ne']

end
end GarrenBoozer.Vacuum
