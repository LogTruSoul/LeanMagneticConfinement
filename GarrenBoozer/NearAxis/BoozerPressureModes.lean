import GarrenBoozer.NearAxis.MagneticPressureSplit
import GarrenBoozer.NearAxis.WeakPressureAssembly
import GarrenBoozer.Vacuum.PeriodicCurlReduction

/-! The exact magnetohydrostatic force balance gives the transverse
quadratic beta equations on every nonzero toroidal Fourier mode of a QA
disk. The calculation uses C² transverse regularity of beta. -/

namespace GarrenBoozer.NearAxis

open Geometry Filter AddCircle
open scoped Topology Nat

noncomputable section

theorem boozerPressureRay_data {T : ℝ} [Fact (0 < T)]
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N : ℝ} {strength : Transverse → ℝ}
    {βTrace βthetaTrace : Transverse → C(AddCircle T, ℂ)}
    (w : Transverse)
    (hβ : ContDiffAt ℝ 2 βTrace 0)
    (hTrace : ∀ᶠ y : Transverse in 𝓝 (0 : Transverse), ∀ theta : ℝ,
      βTrace y (theta : AddCircle T) = (β (transverseSlice theta y) : ℂ))
    (htheta : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      βthetaTrace (r • w) (theta : AddCircle T) = (fderiv ℝ β (transverseSlice theta (r • w)) basisPhi : ℂ))
    (hTube : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      b (transverseSlice theta (r • w)) = strength (r • w) ∧
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice theta (r • w)) B₀ N) :
    (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), WeakToroidalDerivative (βTrace (r • w)) (βthetaTrace (r • w))) ∧
    (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : AddCircle T,
      let y := r • w
      βthetaTrace y theta + ((ι (B₀*diskRadiusSquared y/2)-N) •
        fderiv ℝ βTrace y (poloidalGenerator y)) theta +
        (magneticPressureSource B₀ ι I G P strength y : ℂ) = 0) := by
  have hRay : Tendsto (fun r : ℝ => r • w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun r : ℝ => r • w) (Set.Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    simpa only [zero_smul] using hc.tendsto
  constructor
  · filter_upwards [htheta, hTube, hRay.eventually hTrace] with r hthetar hr hTraceR
    apply Vacuum.weakToroidalDerivative_of_hasDerivAt
    intro theta
    obtain ⟨_, χ, ρ, hEq⟩ := hr theta
    let y := r • w
    have hline : HasDerivAt (fun t : ℝ => transverseSlice t y) basisPhi theta := by
      simpa only [transverseSlice, id_eq, one_smul] using
        ((hasDerivAt_id theta).smul_const basisPhi).const_add (transverseInclusion y)
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt theta
      (hEq.betaDifferentiable.hasFDerivAt.comp_hasDerivAt theta hline)
    have he : (fun t : ℝ => βTrace y (t : AddCircle T)) =
        Complex.ofRealCLM ∘ β ∘ fun t : ℝ => transverseSlice t y := funext hTraceR
    rw [he, hthetar]
    exact h
  · have hNear : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 βTrace (r • w) := by
      exact hRay.eventually (hβ.eventually (by norm_num))
    filter_upwards [htheta, hTube, hNear, hRay.eventually hTrace.eventually_nhds]
      with r hthetar hr hs hTraceNear
    intro θ
    obtain ⟨theta, rfl⟩ := Quotient.exists_rep θ
    obtain ⟨hQA, χ, ρ, hEq⟩ := hr theta
    let e : C(AddCircle T, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ (theta : AddCircle T)
    let y := r • w
    have hβD : DifferentiableAt ℝ βTrace y := hs.differentiableAt (by norm_num)
    have hg := (e.hasFDerivAt.comp y hβD.hasFDerivAt).fderiv
    have hsli : HasFDerivAt (transverseSlice theta) transverseInclusion y :=
      transverseInclusion.hasFDerivAt.add_const _
    have hbD := (hEq.betaDifferentiable.hasFDerivAt.comp y hsli)
    have hh := (Complex.ofRealCLM.hasFDerivAt.comp y hbD).fderiv
    have heq : e ∘ βTrace =ᶠ[𝓝 y] Complex.ofRealCLM ∘ (β ∘ transverseSlice theta) :=
      hTraceNear.mono (fun _ h => h theta)
    rw [heq.fderiv_eq, hh] at hg
    have hAng : (fderiv ℝ (β ∘ transverseSlice theta) y (poloidalGenerator y) : ℂ) =
        (fderiv ℝ βTrace y (poloidalGenerator y)) (theta : AddCircle T) := by
      rw [hbD.fderiv]
      exact congrArg (fun f : Transverse →L[ℝ] ℂ => f (poloidalGenerator y)) hg
    have hval := congrArg (fun t : ℝ => (t : ℂ)) (magneticPressureRow_split_of_equilibrium hEq hQA)
    change βthetaTrace (r • w) (theta : AddCircle T) +
      ((ι (B₀*diskRadiusSquared y/2)-N) • fderiv ℝ βTrace y (poloidalGenerator y))
        (theta : AddCircle T) + (magneticPressureSource B₀ ι I G P strength y : ℂ) = 0
    rw [hthetar]
    push_cast at hval
    simp only [ContinuousMap.smul_apply, Complex.real_smul]
    rw [← hAng]
    simpa [add_assoc, y] using hval

theorem boozerPressureRay_of_mhd {T : ℝ} [Fact (0 < T)]
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N : ℝ} {strength : Transverse → ℝ}
    {βTrace βthetaTrace : Transverse → C(AddCircle T, ℂ)}
    (m : ℤ) (hm : m ≠ 0) (w : Transverse) (hw : w ≠ 0) (ω ω₂ : ℝ)
    (hβ : ContDiffAt ℝ 2 βTrace 0)
    (hTrace : ∀ᶠ y : Transverse in 𝓝 (0 : Transverse), ∀ theta : ℝ,
      βTrace y (theta : AddCircle T) = (β (transverseSlice theta y) : ℂ))
    (htheta : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      βthetaTrace (r • w) (theta : AddCircle T) = (fderiv ℝ β (transverseSlice theta (r • w)) basisPhi : ℂ))
    (hPitch : DiskPeano 2 (fun y => ι (B₀*diskRadiusSquared y/2) - N)
      (MvPolynomial.C ω + MvPolynomial.C ω₂*radiusSquaredPolynomial))
    (hTube : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      b (transverseSlice theta (r • w)) = strength (r • w) ∧
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice theta (r • w)) B₀ N) :
    let d : ℂ := 2*Real.pi*Complex.I*m/T
    let b : ℝ → C(AddCircle T, ℂ) := fun r => βTrace (r • w)
    ∀ k ≤ 2, d * fourierCoeff (((k ! : ℝ)⁻¹ • iteratedDeriv k b 0 : C(AddCircle T, ℂ)) :
        AddCircle T → ℂ) m +
      fourierCoeff ((pitchPoloidalCoefficients βTrace w ω k : C(AddCircle T, ℂ)) : AddCircle T → ℂ) m = 0 := by
  obtain ⟨hWeak, hRaw⟩ := boozerPressureRay_data w hβ hTrace htheta hTube
  exact weakPressureRay_nonzeroMode m hm w hw ω ω₂ hβ hPitch hWeak hRaw

end

end GarrenBoozer.NearAxis
