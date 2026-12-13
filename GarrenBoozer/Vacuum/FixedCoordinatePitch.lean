import GarrenBoozer.Vacuum.FixedLabelTransport

open Filter Topology

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix AddCircle

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Linearize a projected field-line equation in periodic fixed chart
coordinates. The base field has zero meridional component and the reference
rotation rate relative to the chosen disk frame is zero. -/
theorem meridionalVariation_of_fixedCoordinate_pitch {X : ℝ × ℝ → ℝ} {t : ℝ}
    {fieldComponent scale pitch poloidal : ℝ → ℝ} {fieldVariation pitchVariation : ℝ}
    (hX : ContDiffAt ℝ 2 X (0,t))
    (hField : HasDerivAt fieldComponent fieldVariation 0) (hField0 : fieldComponent 0 = 0)
    (hScale : DifferentiableAt ℝ scale 0)
    (hPitch : HasDerivAt pitch pitchVariation 0) (hPitch0 : pitch 0 = 0)
    (hPoloidal : DifferentiableAt ℝ poloidal 0)
    (hLine : ∀ᶠ δ in 𝓝 0,
      deriv (fun σ => X (δ,σ)) t + pitch δ * poloidal δ = scale δ * fieldComponent δ) :
    deriv (familyVariation X) t = scale 0 * fieldVariation - pitchVariation * poloidal 0 := by
  have hMer := hasDerivAt_familyDirectionalDerivative hX (1 : ℝ)
  simp only [fderiv_apply_one_eq_deriv] at hMer
  have hLeft := hMer.add (hPitch.mul hPoloidal.hasDerivAt)
  have hRight := hScale.hasDerivAt.mul hField
  have he : (fun δ => deriv (fun σ => X (δ,σ)) t + pitch δ * poloidal δ) =ᶠ[𝓝 0]
      (fun δ => scale δ * fieldComponent δ) := hLine
  have hEqual := (hLeft.congr_of_eventuallyEq he.symm).deriv.symm.trans hRight.deriv
  simp only [hField0,hPitch0,mul_zero,zero_mul,add_zero,zero_add] at hEqual
  linarith

/-- A correction independent of the toroidal angle disappears in every
nonzero Fourier mode. The periodic lift is the fixed-coordinate variation,
so this result never needs a closed off-axis magnetic line. -/
theorem fourierCoeff_angular_of_constant_pitch {m : ℤ} (hm : m ≠ 0)
    (displacement forcing : ToroidalTrace) (correction : ℂ)
    (hD : ∀ t : ℝ, HasDerivAt (fun s : ℝ => displacement (s : AddCircle (2 * Real.pi)))
      (forcing (t : AddCircle (2 * Real.pi)) - correction) t) :
    fourierCoefficientCLM m forcing =
      ((m : ℂ) * Complex.I) * fourierCoefficientCLM m displacement := by
  let k : ToroidalTrace := ContinuousMap.const _ correction
  have hWeak := weakToroidalDerivative_of_hasDerivAt displacement (forcing-k) hD
  have h := fourierCoeff_weakToroidalDerivative hWeak m
  rw [angularMultiplier] at h
  have hk : fourierCoefficientCLM m k = 0 := by
    rw [fourierCoefficientCLM_apply]
    change fourierCoeff (fun _ : AddCircle (2 * Real.pi) => correction) m = 0
    rw [fourierCoeff_const]
    simp [hm]
  change fourierCoefficientCLM m (forcing-k) = _ at h
  simpa only [map_sub,hk,sub_zero,fourierCoefficientCLM_apply] using h

/-- In fixed geometric-angle coordinates, an angle-independent circular
reference section has an angle-independent transverse directional derivative. -/
theorem poloidalDerivative_at_angleIndependentReference
    {referenceSection : Transverse → ℝ → ℝ} {profile : Transverse → ℝ} {w v : Transverse}
    (hSection : ∀ t, (fun a => referenceSection a t) =ᶠ[𝓝 w] profile) (t : ℝ) :
    fderiv ℝ (fun a => referenceSection a t) w v = fderiv ℝ profile w v := by
  rw [(hSection t).fderiv_eq]

/-- At fixed chart coordinates a variable pitch contributes only a constant
at first order when the circular reference section is independent of angle.
The nonzero-mode line equation follows from the periodic chart traces. -/
theorem fourierCoeff_fixedCoordinate_pitch {X fieldComponent scale poloidal : ℝ × ℝ → ℝ}
    {pitch : ℝ → ℝ} {pitchVariation radius : ℝ} {m : ℤ} (hm : m ≠ 0)
    {referenceSection : Transverse → ℝ → ℝ} {profile : Transverse → ℝ} {w v : Transverse}
    (displacement fieldTrace : ToroidalTrace)
    (hX : ∀ t, ContDiffAt ℝ 2 X (0,t))
    (hField : ∀ t : ℝ, ∃ a : ℝ, HasDerivAt (fun δ => fieldComponent (δ,t)) a 0 ∧
      (a : ℂ) = fieldTrace (t : AddCircle (2 * Real.pi)))
    (hField0 : ∀ t, fieldComponent (0,t) = 0)
    (hScale : ∀ t, DifferentiableAt ℝ (fun δ => scale (δ,t)) 0)
    (hScale0 : ∀ t, scale (0,t) = radius^2)
    (hPitch : HasDerivAt pitch pitchVariation 0) (hPitch0 : pitch 0 = 0)
    (hPoloidal : ∀ t, DifferentiableAt ℝ (fun δ => poloidal (δ,t)) 0)
    (hPoloidal0 : ∀ t, poloidal (0,t) = fderiv ℝ (fun a => referenceSection a t) w v)
    (hSection : ∀ t, (fun a => referenceSection a t) =ᶠ[𝓝 w] profile)
    (hLine : ∀ t, ∀ᶠ δ in 𝓝 0, deriv (fun σ => X (δ,σ)) t +
      pitch δ * poloidal (δ,t) = scale (δ,t) * fieldComponent (δ,t))
    (hDisplacement : ∀ t : ℝ, displacement (t : AddCircle (2 * Real.pi)) =
      ((familyVariation X t : ℝ) : ℂ)) :
    fourierCoefficientCLM m ((radius^2 : ℝ) • fieldTrace) =
      ((m : ℂ) * Complex.I) * fourierCoefficientCLM m displacement := by
  let c := pitchVariation * fderiv ℝ profile w v
  apply fourierCoeff_angular_of_constant_pitch hm _ _ (c : ℂ)
  intro t
  obtain ⟨a,ha,haTrace⟩ := hField t
  have hDeriv := meridionalVariation_of_fixedCoordinate_pitch (hX t) ha (hField0 t)
    (hScale t) hPitch hPitch0 (hPoloidal t) (hLine t)
  rw [hScale0 t,hPoloidal0 t,poloidalDerivative_at_angleIndependentReference hSection] at hDeriv
  have hF := ((hX t).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    (by norm_num)
  have hSlice : DifferentiableAt ℝ (fun s : ℝ => ((0 : ℝ),s)) t := by fun_prop
  have hComp := hF.comp t hSlice
  let L := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ),(0 : ℝ))
  have he : DifferentiableAt ℝ (familyVariation X) t := L.differentiableAt.comp t hComp
  rw [show (fun s : ℝ => displacement (s : AddCircle (2 * Real.pi))) =
    Complex.ofRealCLM ∘ familyVariation X from funext hDisplacement]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t he.hasDerivAt
  apply hd.congr_deriv
  simp [hDeriv,← haTrace,Complex.real_smul,c]

end GarrenBoozer.Vacuum
