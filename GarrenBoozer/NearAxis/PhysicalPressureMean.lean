import GarrenBoozer.NearAxis.MagneticPressureProfiles
import GarrenBoozer.NearAxis.CircularPressure

namespace GarrenBoozer.NearAxis

open Geometry Filter Set MvPolynomial AddCircle MeasureTheory
open scoped Topology

noncomputable section

private theorem angularDiskTaylor_peano {f : Transverse → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    PeanoJet 2 (fun w => fderiv ℝ f w (poloidalGenerator w))
      (angularDerivative (diskTaylor f 2)) := by
  have hPartial (i : Fin 2) : DiskPeano 1 (transversePartial f i) (pderiv i (diskTaylor f 2)) := by
    rw [← diskTaylor_transversePartial_one hf i]
    exact diskPeano_diskTaylor ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply
      contDiffAt_const)
  have h := ((hPartial 1).mul_coordinate 0).toPeanoJet.sub ((hPartial 0).mul_coordinate 1).toPeanoJet
  have he : (fun w => fderiv ℝ f w (poloidalGenerator w)) =
      ((fun w => transversePartial f 1 w*w 0)-(fun w => transversePartial f 0 w*w 1)) := by
    funext w
    simp [poloidalGenerator, transversePartial, mul_comm]
  rw [he]
  simpa only [angularDerivative, uPoly, vPoly, mul_comm] using h

/-- The toroidal mean of the true magnetic differential equation gives
the degree-two polynomial equation for the mean β, with the actual flux
and strength source. The angular derivative integrates to zero before
any transverse derivatives are taken. -/
theorem boozerPressureMeanJet_of_mhd {T : ℝ} [Fact (0 < T)]
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N : ℝ} {strength : Transverse → ℝ}
    {βTrace βthetaTrace : Transverse → C(AddCircle T, ℂ)} {s : DiskPolynomial ℝ}
    (ω ω₂ : ℝ) (hβ : ContDiffAt ℝ 2 βTrace 0)
    (hTrace : ∀ᶠ y : Transverse in 𝓝 (0 : Transverse), ∀ theta : ℝ,
      βTrace y (theta : AddCircle T) = (β (transverseSlice theta y) : ℂ))
    (hTheta : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      βthetaTrace (r • w) (theta : AddCircle T) = (fderiv ℝ β (transverseSlice theta (r • w)) basisPhi : ℂ))
    (hPitch : DiskPeano 2 (fun y => ι (B₀*diskRadiusSquared y/2)-N)
      (C ω + C ω₂*radiusSquaredPolynomial))
    (hSource : PeanoJet 2 (magneticPressureSource B₀ ι I G P strength) s)
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      b (transverseSlice t (r • w)) = strength (r • w) ∧
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t (r • w)) B₀ N) :
    let βMean : Transverse → ℝ := fun w => (fourierCoefficientCLM 0 (βTrace w)).re
    JetEq 2 (((C ω+C ω₂*radiusSquaredPolynomial)*angularDerivative (diskTaylor βMean 2))+s) 0 := by
  intro βMean
  let L : C(AddCircle T,ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((fourierCoefficientCLM 0).restrictScalars ℝ)
  let pitch := fun w : Transverse => ι (B₀*diskRadiusSquared w/2)-N
  let source := magneticPressureSource B₀ ι I G P strength
  have hMean : ContDiffAt ℝ 2 βMean 0 := L.contDiff.contDiffAt.comp 0 hβ
  apply ((hPitch.toPeanoJet.mul (angularDiskTaylor_peano hMean)).add hSource).eq_zero_of_rays
  intro w hw
  obtain ⟨hWeak, hRaw⟩ := boozerPressureRay_data w hβ hTrace (hTheta w hw) (hTube w hw)
  have hr : Tendsto (fun r : ℝ => r • w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun r : ℝ => r • w) (Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    simpa only [zero_smul] using hc.tendsto
  filter_upwards [hWeak, hRaw, hr.eventually (hβ.eventually (by norm_num))]
    with r hW hR hReg
  let y := r • w
  let R : C(AddCircle T,ℂ) :=
    pitch y • fderiv ℝ βTrace y (poloidalGenerator y) + ContinuousMap.const _ (source y : ℂ)
  have hInt (a : C(AddCircle T, ℂ)) : Integrable (a : AddCircle T → ℂ) haarAddCircle :=
    a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : ((βthetaTrace y : AddCircle T → ℂ) + (R : AddCircle T → ℂ)) = 0 := by
    funext θ
    simpa only [R, pitch, source, ContinuousMap.add_apply, ContinuousMap.const_apply, Pi.add_apply,
      Pi.zero_apply, add_assoc] using hR θ
  have hx := congrArg (fun a : AddCircle T → ℂ => fourierCoeff a 0) hz
  have hD : fourierCoeff (βthetaTrace y : AddCircle T → ℂ) 0 = 0 := by
    rw [fourierCoeff_weakToroidalDerivative hW 0]
    simp
  rw [congrFun (fourierCoeff.add (hInt _) (hInt _)) 0] at hx
  change fourierCoeff (βthetaTrace y : AddCircle T → ℂ) 0 + fourierCoeff (R : AddCircle T → ℂ) 0 =
    fourierCoeff (0 : AddCircle T → ℂ) 0 at hx
  rw [hD, zero_add] at hx
  have hZero : fourierCoeff (0 : AddCircle T → ℂ) 0 = 0 := by simp [fourierCoeff]
  rw [hZero] at hx
  have hProj := (L.hasFDerivAt.comp y (hReg.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  change pitch y * fderiv ℝ (L ∘ βTrace) y (poloidalGenerator y) + source y = 0
  rw [hProj]
  have hc : L (ContinuousMap.const (AddCircle T) (source y : ℂ)) = source y := by
    change (fourierCoeff (fun _ : AddCircle T => (source y : ℂ)) 0).re = source y
    rw [fourierCoeff_const]
    simp
  have hR0 : L R = 0 := congrArg Complex.re hx
  simpa only [R, map_add, map_smul, hc, smul_eq_mul, ContinuousLinearMap.comp_apply] using hR0

end

end GarrenBoozer.NearAxis
