import GarrenBoozer.Vacuum.PotentialJet
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace GarrenBoozer.Vacuum

/-- A closed one-form's nonzero angular mode is exact locally. The two
closedness rows involving the angular coefficient determine its potential. -/
theorem closed_mode_potential (d aR aZ : ℂ) (hd : d ≠ 0)
    {φR φZ : ℝ → ℂ} {R Z : ℝ}
    (hR : HasDerivAt φR (d*aR) R) (hZ : HasDerivAt φZ (d*aZ) Z) :
    HasDerivAt (fun r => φR r/d) aR R ∧ HasDerivAt (fun z => φZ z/d) aZ Z := by
  constructor
  · simpa only [mul_div_cancel_left₀ aR hd] using hR.div_const d
  · simpa only [mul_div_cancel_left₀ aZ hd] using hZ.div_const d

/-- At a positively oriented purely toroidal field, the first variation of
Euclidean strength is the first variation of the toroidal component. -/
theorem strength_firstVariation {bR bZ bφ : ℝ → ℝ} {r z q : ℝ}
    (hR : HasDerivAt bR r 0) (hZ : HasDerivAt bZ z 0) (hφ : HasDerivAt bφ q 0)
    (hR₀ : bR 0 = 0) (hZ₀ : bZ 0 = 0) (hφ₀ : 0 < bφ 0) :
    HasDerivAt (fun e => Real.sqrt (bR e ^ 2+bZ e ^ 2+bφ e ^ 2)) q 0 := by
  have hs : HasDerivAt (fun e => bR e ^ 2+bZ e ^ 2+bφ e ^ 2)
      (2*bR 0*r+2*bZ 0*z+2*bφ 0*q) 0 := by
    have h := HasDerivAt.add (HasDerivAt.add (hR.pow 2) (hZ.pow 2)) (hφ.pow 2)
    change HasDerivAt (fun e => bR e ^ 2+bZ e ^ 2+bφ e ^ 2) _ 0 at h
    simpa using h
  have hnonzero : bR 0 ^ 2+bZ 0 ^ 2+bφ 0 ^ 2 ≠ 0 := by
    rw [hR₀,hZ₀]
    positivity
  have hnorm : (2*bR 0*r+2*bZ 0*z+2*bφ 0*q) /
      (2*Real.sqrt (bR 0 ^ 2+bZ 0 ^ 2+bφ 0 ^ 2)) = q := by
    simp [hR₀,hZ₀,Real.sqrt_sq hφ₀.le]
    field_simp
  simpa only [hnorm] using HasDerivAt.sqrt hs hnonzero

/-- The fixed-label toroidal strength includes radial advection of the
unperturbed (1/R) field. This calculation concerns real paths. -/
theorem toroidal_advection {ρ euler : ℝ → ℝ} {R a : ℝ}
    (hρ : HasDerivAt ρ a 0) (hR : ρ 0 = R) (hpos : 0 < R)
    (he : DifferentiableAt ℝ euler 0) :
    HasDerivAt (fun e => (ρ e)⁻¹ + e*euler e) (euler 0 - a/R^2) 0 := by
  have hlin : HasDerivAt (fun e => e*euler e) (euler 0) 0 := by
    have h := HasDerivAt.mul (hasDerivAt_id (0 : ℝ)) he.hasDerivAt
    change HasDerivAt (fun e => e*euler e) _ 0 at h
    simpa using h
  have hi := HasDerivAt.add (hρ.inv (hR ▸ hpos.ne')) hlin
  change HasDerivAt (fun e => (ρ e)⁻¹ + e*euler e) _ 0 at hi
  have hval : -a / ρ 0 ^ 2 + euler 0 = euler 0 - a/R^2 := by rw [hR]; ring
  simpa only [hval] using hi

/-- The advection formula of eq. (vacuum-mode) after the first field-line
equation solves for the fixed-label radial displacement. -/
theorem fixedLabel_mode_strength (d R x V VR a : ℂ) (hd : d ≠ 0) (hR : R ≠ 0)
    (hx : d^2 = -x) (ha : d*a = R^2*VR) :
    d*V/R - a/R^2 = -(R*VR+x*V)/(d*R) := by
  field_simp
  linear_combination R*V*hx - ha

/-- Cylindrical divergence at a harmonic mode equals the scalar modal
Laplacian of the potential. -/
theorem modal_divergence (d R x V VR VRR VZZ : ℂ)
    (hR : R ≠ 0) (hx : d^2 = -x) :
    (VR+R*VRR)/R + VZZ + d*(d*V/R)/R =
      VRR+VR/R+VZZ-x*V/R^2 := by
  field_simp
  linear_combination V*hx

end GarrenBoozer.Vacuum
