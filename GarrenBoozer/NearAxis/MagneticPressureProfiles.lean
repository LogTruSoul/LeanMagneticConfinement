import GarrenBoozer.NearAxis.BoozerPressureModes
import GarrenBoozer.NearAxis.PhysicalProfileJets
import GarrenBoozer.NearAxis.RadialTaylor

/-! The magnetic differential source has a genuine quadratic jet at the
axis, using only the one-sided flux derivatives required by the paper. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Set Filter AddCircle Asymptotics Geometry MeasureTheory
open scoped Topology BigOperators Nat

noncomputable section

theorem contDiffOn_scaledFlux {f : ℝ → ℝ} {B₀ a : ℝ} {n : WithTop ℕ∞}
    (hB₀ : 0 < B₀) (hf : ContDiffOn ℝ n f (Icc 0 (B₀*a/2))) :
    ContDiffOn ℝ n (fun q : ℝ => f (B₀*q/2)) (Icc 0 a) := by
  let scale := fun q : ℝ => B₀*q/2
  have hs : ContDiff ℝ n scale := by dsimp [scale]; fun_prop
  apply hf.comp hs.contDiffOn
  intro q hq
  exact ⟨div_nonneg (mul_nonneg hB₀.le hq.1) (by norm_num),
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq.2 hB₀.le) (by norm_num)⟩

/-- The first-order jet of a differentiated flux profile. Its second
coefficient includes the physical flux rescaling, inside the derivative. -/
def fluxDerivativeDiskJet (f : ℝ → ℝ) (B₀ a : ℝ) : DiskPolynomial ℝ :=
  let g := fun q => derivWithin f (Icc 0 (B₀*a/2)) (B₀*q/2)
  C (g 0) + C (iteratedDerivWithin 1 g (Icc 0 a) 0)*radiusSquaredPolynomial

theorem magneticPressureSource_peano {ι I G P : ℝ → ℝ} {b : Transverse → ℝ} {B₀ a : ℝ}
    (hB₀ : 0 < B₀) (ha : 0 < a)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (B₀*a/2)))
    (hI₀ : I 0 = 0) (hb : ContDiffAt ℝ 2 b 0) (hb₀ : b 0 ≠ 0) :
    let iq := fun q : ℝ => ι (B₀*q/2)
    let Gq := fun q : ℝ => G (B₀*q/2)
    let Iq := fun q : ℝ => I (B₀*q/2)
    let q := radiusSquaredPolynomial
    let ij := C (iq 0) + C (iteratedDerivWithin 1 iq (Icc 0 a) 0)*q
    let h := C (Gq 0) + (C (iteratedDerivWithin 1 Gq (Icc 0 a) 0) +
      C (iq 0 * iteratedDerivWithin 1 Iq (Icc 0 a) 0))*q
    let t := h*transverseInverse 2 (diskTaylor b 2*diskTaylor b 2)
    PeanoJet 2 (magneticPressureSource B₀ ι I G P b)
      (0 - fluxDerivativeDiskJet G B₀ a - ij*fluxDerivativeDiskJet I B₀ a - fluxDerivativeDiskJet P B₀ a*t) := by
  intro iq Gq Iq q ij h t
  have hqG : ContDiffOn ℝ 2 Gq (Icc 0 a) := contDiffOn_scaledFlux hB₀ hG
  have hqI : ContDiffOn ℝ 2 Iq (Icc 0 a) := contDiffOn_scaledFlux hB₀ hI
  have hqi : ContDiffOn ℝ 1 iq (Icc 0 a) := contDiffOn_scaledFlux hB₀ hι
  let Q := diskRadiusSquared
  have hi := (diskPeano_firstOrderFluxProfile ha hqi).toPeanoJet
  have hGp : PeanoJet 2 (fun w => Gq (Q w))
      (C (Gq 0) + C (iteratedDerivWithin 1 Gq (Icc 0 a) 0)*q) :=
    (diskPeano_firstOrderFluxProfile ha (hqG.of_le (by norm_num))).toPeanoJet
  have hIp : PeanoJet 2 (fun w => Iq (Q w))
      (C (iteratedDerivWithin 1 Iq (Icc 0 a) 0)*q) := by
    have h0 : Iq 0 = 0 := by simp [Iq, hI₀]
    simpa [h0] using (diskPeano_firstOrderFluxProfile ha (hqI.of_le (by norm_num))).toPeanoJet
  let ii := iteratedDerivWithin 1 Iq (Icc 0 a) 0
  let ig := iteratedDerivWithin 1 iq (Icc 0 a) 0
  have hH : PeanoJet 2 (fun w => Gq (Q w)+iq (Q w)*Iq (Q w)) h := by
    apply (hGp.add (hi.mul hIp)).congr_poly
    have hq : VanishesBelow 2 q := by
      apply vanishesBelow_of_homogeneous
      exact ((isHomogeneous_X (R := ℝ) (0 : Fin 2)).pow 2).add
        ((isHomogeneous_X (R := ℝ) (1 : Fin 2)).pow 2)
    have hh := ((hq.mul hq).mul_left (C (ig*ii)))
    have he : C (Gq 0) + C (iteratedDerivWithin 1 Gq (Icc 0 a) 0)*q +
        ij * (C ii*q) - h = C (ig*ii)*(q*q) := by
      dsimp [h, ij, ig, ii]
      simp only [map_mul]
      ring
    intro k hk
    have hz := hh k (by omega)
    rw [← he, coeff_sub] at hz
    exact sub_eq_zero.mp hz
  let bp := diskTaylor b 2
  have hbP := (diskPeano_diskTaylor hb).toPeanoJet
  have hbpc : bp.coeff 0 ≠ 0 := by rw [diskTaylor_coeff_zero]; exact hb₀
  have hc : (bp*bp).coeff 0 ≠ 0 := by
    change constantCoeff (bp*bp) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hbpc hbpc
  have hT := hH.div_by_transverseInverse (hbP.mul hbP)
    (hb.continuousAt.mul hb.continuousAt) (mul_ne_zero hb₀ hb₀) hc
  have hG' := (diskPeano_fluxProfileDerivative hB₀ ha hG).toPeanoJet
  have hI' := (diskPeano_fluxProfileDerivative hB₀ ha hI).toPeanoJet
  have hP' := (diskPeano_fluxProfileDerivative hB₀ ha hP).toPeanoJet
  have he : magneticPressureSource B₀ ι I G P b = ((fun _ => 0) -
      (fun w => deriv G (B₀*Q w/2)) - (fun w => iq (Q w)) * (fun w => deriv I (B₀*Q w/2)) -
      (fun w => deriv P (B₀*Q w/2)) * ((fun w => Gq (Q w)+iq (Q w)*Iq (Q w))/(b*b))) := by
    funext w
    simp [magneticPressureSource, iq, Gq, Iq, Q, pow_two]
  rw [he]
  simpa only [fluxDerivativeDiskJet, t, map_zero] using
    ((((PeanoJet.const 2 0).sub hG').sub (hi.mul hI')).sub (hP'.mul hT))

private theorem source_radial_peano {T : ℝ} [Fact (0 < T)]
    {f : Transverse → ℝ} {p : DiskPolynomial ℝ} {w : Transverse} (hw : w ≠ 0)
    (h : PeanoJet 2 f p) :
    (fun r : ℝ => ContinuousMap.const (AddCircle T) (f (r • w) : ℂ) -
      ∑ k ∈ Finset.range 3, r^k • ContinuousMap.const (AddCircle T) (eval w (homogeneousComponent k p) : ℂ))
      =o[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
  let L : ℝ →L[ℝ] C(AddCircle T, ℂ) :=
    (ContinuousLinearMap.const ℝ (AddCircle T)).comp Complex.ofRealCLM
  have hp : DiskPeano 2 f (truncate 2 p) := h
  have he (r : ℝ) : eval (r • w) (truncate 2 p) =
      ∑ k ∈ Finset.range 3, r^k • eval w (homogeneousComponent k p) := by
    rw [truncate, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact (homogeneousComponent_isHomogeneous k p).eval_smul r w
  have hr := (hp.2 w hw).congr_left (fun r => by rw [he])
  exact radialTaylor_apply_continuousLinearMap L hr

/-- The quadratic weak magnetic pressure equation on every toroidal
mode, including the zero mode that determines the mean profile. -/
theorem boozerPressureRay_allModes {T : ℝ} [Fact (0 < T)]
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N : ℝ} {strength : Transverse → ℝ}
    {βTrace βthetaTrace : Transverse → C(AddCircle T, ℂ)} {s : DiskPolynomial ℝ}
    (m : ℤ) (w : Transverse) (hw : w ≠ 0) (ω ω₂ : ℝ)
    (hβ : ContDiffAt ℝ 2 βTrace 0)
    (hTrace : ∀ᶠ y : Transverse in 𝓝 (0 : Transverse), ∀ theta : ℝ,
      βTrace y (theta : AddCircle T) = (β (transverseSlice theta y) : ℂ))
    (htheta : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      βthetaTrace (r • w) (theta : AddCircle T) = (fderiv ℝ β (transverseSlice theta (r • w)) basisPhi : ℂ))
    (hPitch : DiskPeano 2 (fun y => ι (B₀*diskRadiusSquared y/2) - N)
      (C ω + C ω₂*radiusSquaredPolynomial))
    (hSource : PeanoJet 2 (magneticPressureSource B₀ ι I G P strength) s)
    (hTube : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      b (transverseSlice theta (r • w)) = strength (r • w) ∧
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice theta (r • w)) B₀ N) :
    let d : ℂ := 2*Real.pi*Complex.I*m/T
    let ray : ℝ → C(AddCircle T, ℂ) := fun r => βTrace (r • w)
    ∀ k ≤ 2, d * fourierCoeff (((k ! : ℝ)⁻¹ • iteratedDeriv k ray 0 : C(AddCircle T, ℂ)) :
        AddCircle T → ℂ) m +
      fourierCoeff ((pitchPoloidalCoefficients βTrace w ω k +
        ContinuousMap.const (AddCircle T) (eval w (homogeneousComponent k s) : ℂ) :
          C(AddCircle T, ℂ)) : AddCircle T → ℂ) m = 0 := by
  obtain ⟨hWeak, hRaw⟩ := boozerPressureRay_data w hβ hTrace htheta hTube
  have hInt : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      Integrable (βthetaTrace (r • w) : AddCircle T → ℂ) haarAddCircle :=
    Eventually.of_forall (fun r => (βthetaTrace (r • w)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  refine weakPressureRay_coefficients m w hw ω ω₂ hβ hPitch (source_radial_peano hw hSource)
    hWeak hInt ?_
  filter_upwards [hRaw] with r hr theta
  simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply, add_assoc] using hr theta

end

end GarrenBoozer.NearAxis
