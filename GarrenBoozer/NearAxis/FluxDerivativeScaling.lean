import GarrenBoozer.NearAxis.MagneticPressureProfiles
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace GarrenBoozer.NearAxis

open Set MvPolynomial

/-- The radial coefficients of the actual flux derivative include the
chain-rule factor from the paper's normalization ψ = B₀ r²/2.
The one-sided derivatives are taken at the closed radial endpoint. -/
theorem fluxDerivativeDiskJet_eq_scaledCoefficients {f : ℝ → ℝ} {B₀ a : ℝ}
    (hB₀ : 0 < B₀) (ha : 0 < a) (hf : ContDiffOn ℝ 2 f (Icc 0 (B₀*a/2))) :
    let qf := fun q : ℝ => f (B₀*q/2)
    let f₂ := iteratedDerivWithin 1 qf (Icc 0 a) 0
    let f₄ := iteratedDerivWithin 2 qf (Icc 0 a) 0 / 2
    fluxDerivativeDiskJet f B₀ a =
      C (2*f₂/B₀) + C (4*f₄/B₀)*radiusSquaredPolynomial := by
  intro qf f₂ f₄
  let u := Icc (0 : ℝ) a
  let s := Icc (0 : ℝ) (B₀*a/2)
  let scale := fun q : ℝ => B₀*q/2
  let g := fun q => derivWithin f s (scale q)
  have hmap : MapsTo scale u s := by
    intro q hq
    exact ⟨div_nonneg (mul_nonneg hB₀.le hq.1) (by norm_num),
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq.2 hB₀.le) (by norm_num)⟩
  have hu : UniqueDiffOn ℝ u := uniqueDiffOn_Icc ha
  have hu₀ : 0 ∈ u := ⟨le_rfl,ha.le⟩
  have hEq : EqOn g (fun q => (2/B₀) * derivWithin qf u q) u := by
    intro q hq
    have hD := ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn
      (by norm_num) (scale q) (hmap hq)).hasDerivWithinAt
    have hScale : HasDerivAt scale (B₀/2) q := by
      change HasDerivAt (fun x : ℝ => B₀*id x/2) (B₀/2) q
      simpa only [mul_one] using (((hasDerivAt_id q).const_mul B₀).div_const 2)
    have hChain : derivWithin qf u q = g q*(B₀/2) :=
      (hD.comp q hScale.hasDerivWithinAt hmap).derivWithin (hu q hq)
    change g q = (2/B₀) * derivWithin qf u q
    rw [hChain]
    field_simp
  have hqf : ContDiffOn ℝ 2 qf u := contDiffOn_scaledFlux hB₀ hf
  have hqD : ContDiffOn ℝ 1 (derivWithin qf u) u := hqf.derivWithin hu (by norm_num)
  have hSecond : derivWithin (derivWithin qf u) u 0 = iteratedDerivWithin 2 qf u 0 := by
    have he : iteratedDerivWithin 2 qf u = derivWithin (derivWithin qf u) u := by
      change iteratedDerivWithin (1+1) qf u = _
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact congrFun he.symm _
  have hSlope : iteratedDerivWithin 1 g u 0 = 4*f₄/B₀ := by
    rw [iteratedDerivWithin_one, derivWithin_congr hEq (hEq hu₀),
      derivWithin_const_mul _ (hqD.differentiableOn (by norm_num) 0 hu₀), hSecond]
    dsimp only [f₄, u]
    ring
  have hBase : g 0 = 2*f₂/B₀ := by
    rw [hEq hu₀]
    dsimp only [f₂, u]
    rw [iteratedDerivWithin_one]
    ring
  change C (g 0) + C (iteratedDerivWithin 1 g u 0)*radiusSquaredPolynomial = _
  rw [hBase, hSlope]

end GarrenBoozer.NearAxis
