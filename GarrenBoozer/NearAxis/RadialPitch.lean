import GarrenBoozer.NearAxis.DiskFluxTaylor
import GarrenBoozer.NearAxis.DiskDerivativeTaylor
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The poloidal derivative degenerates to first order on the axis.
Multiplication by its transverse coordinate raises the genuine Peano order. -/

namespace GarrenBoozer.NearAxis

open Asymptotics Filter
open scoped Topology

/-- A C¹ angular coefficient needs only a linear expansion when it is
multiplied by a transverse coordinate. The nonconstant pitch begins at
quadratic order and has no contribution to the resulting quadratic jet. -/
theorem radial_pitch_times_angular_peano {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ω : ℝ → ℝ} {L : ℝ → V} {ω₀ : ℝ} {L₀ L₁ : V}
    (hω : (fun r => ω r-ω₀) =O[𝓝[>] (0 : ℝ)] (fun r => r^2))
    (hL : (fun r => L r-L₀-r • L₁) =o[𝓝[>] (0 : ℝ)] (fun r => r))
    (hcont : ContinuousAt L 0) :
    (fun r => ω r • (r • L r)-r • (ω₀ • L₀)-r^2 • (ω₀ • L₁))
      =o[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
  let l := 𝓝[>] (0 : ℝ)
  have hLbig : L =O[l] (fun _ => (1 : ℝ)) :=
    (hcont.continuousWithinAt (s := Set.Ioi 0)).tendsto.isBigO_one ℝ
  have hLr : (fun r => r • L r) =O[l] (fun r : ℝ => r) := by
    exact ((isBigO_refl (fun r : ℝ => r) l).smul hLbig).congr_right (fun r => mul_one r)
  have hErr' : (fun r => (ω r-ω₀) • (r • L r)) =O[l] (fun r => r^3) :=
    (hω.smul hLr).congr_right (fun r => (pow_succ r 2).symm)
  have hErr : (fun r => (ω r-ω₀) • (r • L r)) =o[l] (fun r => r^2) :=
    hErr'.trans_isLittleO ((isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3)).mono nhdsWithin_le_nhds)
  have hMain : (fun r => r • (ω₀ • (L r-L₀-r • L₁))) =o[l] (fun r => r^2) :=
    ((isBigO_refl (fun r : ℝ => r) l).smul_isLittleO (hL.const_smul_left ω₀)).congr_right
      (fun r => (pow_two r).symm)
  refine (hErr.add hMain).congr_left (fun r => ?_)
  simp only [smul_sub, smul_smul, pow_two]
  match_scalars <;> ring

/-- A first-order flux pitch profile starts in even transverse order.
This estimate applies on a ray without taking another radial derivative. -/
theorem fluxPitch_radial_bigO {p : Transverse → ℝ} (a b : ℝ) (w : Transverse)
    (hw : w ≠ 0)
    (hp : DiskPeano 2 p (MvPolynomial.C a + MvPolynomial.C b*radiusSquaredPolynomial)) :
    (fun r => p (r • w)-a) =O[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
  have he (r : ℝ) : MvPolynomial.eval (r • w)
      (MvPolynomial.C a + MvPolynomial.C b*radiusSquaredPolynomial) =
      a+b*diskRadiusSquared w*r^2 := by
    simp [radiusSquaredPolynomial, diskRadiusSquared, smul_eq_mul]
    ring
  have hconst := isBigO_const_mul_self (b*diskRadiusSquared w) (fun r : ℝ => r^2) (𝓝[>] (0 : ℝ))
  refine ((hp.2 w hw).isBigO.add hconst).congr_left (fun r => ?_)
  simp only [he]
  ring

def poloidalGenerator (w : Transverse) : Transverse :=
  w 0 • transverseBasis 1 - w 1 • transverseBasis 0

/-- The true angular derivative of a C² disk field valued in a space of
continuous toroidal traces has a quadratic expansion after applying
the flux pitch. -/
theorem pitchPoloidal_radial_peano {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Transverse → V} {p : Transverse → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (a b : ℝ) (hp : DiskPeano 2 p (MvPolynomial.C a + MvPolynomial.C b*radiusSquaredPolynomial))
    (w : Transverse) (hw : w ≠ 0) :
    let L₀ := fderiv ℝ f 0 (poloidalGenerator w)
    let L₁ := fderiv ℝ (fderiv ℝ f) 0 w (poloidalGenerator w)
    (fun r => p (r • w) • fderiv ℝ f (r • w) (poloidalGenerator (r • w)) -
      r • (a • L₀) - r^2 • (a • L₁)) =o[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
  intro L₀ L₁
  let v := poloidalGenerator w
  let L := fun r : ℝ => fderiv ℝ f (r • w) v
  have hF : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun r : ℝ => r • w) w 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hL := (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  have hLD : HasDerivAt L L₁ 0 := by simpa [L, v, L₁] using hL
  have hR : (fun r => L r-L₀-r • L₁) =o[𝓝[>] (0 : ℝ)] (fun r => r) := by
    have h := hLD.isLittleO.mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa [L, v, L₀] using h
  have hpw := fluxPitch_radial_bigO a b w hw hp
  have h := radial_pitch_times_angular_peano hpw hR hLD.continuousAt
  have hgen (r : ℝ) : poloidalGenerator (r • w) = r • poloidalGenerator w := by
    simp only [poloidalGenerator, Pi.smul_apply, smul_eq_mul, smul_sub, smul_smul]
  exact h.congr_left (fun r => by simp [hgen, L, v])

end GarrenBoozer.NearAxis
