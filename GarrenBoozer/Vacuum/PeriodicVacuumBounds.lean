import GarrenBoozer.Vacuum.PeriodicCurlReduction
import GarrenBoozer.Vacuum.EulerianVariation
import Mathlib.Data.Int.Lemmas

/-! Combining Euclidean vacuum variation with the local Fourier strength
estimates, retaining the assumptions on the angular traces and magnetic labels. -/

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Filter AddCircle Matrix
open scoped Topology

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable section

/-- Axis tangency supplies the two weak angular displacement equations of
the first-order circular-vacuum calculation. -/
theorem weak_axisDisplacement_of_tangency {B : ℝ × Vec3 ℝ → Vec3 ℝ}
    {R Z : ℝ × ℝ → ℝ} (A : Fin 3 → Transverse → ToroidalTrace) (F G : ToroidalTrace)
    (hR : ∀ t, ContDiffAt ℝ 2 R (0,t)) (hZ : ∀ t, ContDiffAt ℝ 2 Z (0,t))
    (hR0 : ∀ t, R (0,t) = 1) (hZ0 : ∀ t, Z (0,t) = 0)
    (hB : ∀ t, DifferentiableAt ℝ B (0,circularLinePosition R Z 0 t))
    (hBase : ∀ t, ∀ᶠ δ in 𝓝 0, B (0,circularLinePosition R Z δ t) =
      (R (δ,t))⁻¹ • circleTangent t)
    (hTangency : ∀ t, ∀ᶠ δ in 𝓝 0, ∃ χ : ℝ, deriv (circularLinePosition R Z δ) t =
      χ • B (δ,circularLinePosition R Z δ t))
    (hA : ∀ (j : Fin 3) (t : ℝ), A j 0 (t : AddCircle (2*Real.pi)) =
      (cylindricalCovectorComponent (eulerianVariation B) j (transverseSlice t 0) : ℂ))
    (hF : ∀ t : ℝ, F (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation R t))
    (hG : ∀ t : ℝ, G (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation Z t)) :
    WeakToroidalDerivative F (A 0 0) ∧ WeakToroidalDerivative G (A 1 0) := by
  have hq (t : ℝ) : circularLinePosition R Z 0 t = centeredCylindricalChart (transverseSlice t 0) := by
    rw [transverseSlice_coordinates]
    unfold circularLinePosition centeredCylindricalChart
    rw [hR0, hZ0]
    ext i
    fin_cases i <;> simp [circleRadial]
  have h(t : ℝ) := vacuumLineDisplacements_of_tangency t (hR t) (hZ t)
    (by rw [hR0]; norm_num) (hB t) (hBase t) (hTangency t)
  have hf (t : ℝ) : Complex.ofReal (deriv (familyVariation R) t) =
      A 0 0 (t : AddCircle (2*Real.pi)) := by
    rw [hA 0 t, (cylindricalCovector_meridional _ _).1, (h t).1, hR0 t, one_pow, one_mul, hq t]
    rw [transverseSlice_coordinates]
    rfl
  have hg (t : ℝ) : Complex.ofReal (deriv (familyVariation Z) t) =
      A 1 0 (t : AddCircle (2*Real.pi)) := by
    rw [hA 1 t, (cylindricalCovector_meridional _ _).2, (h t).2, hR0 t, one_pow, one_mul, hq t]
  constructor
  · apply weakToroidalDerivative_of_hasDerivAt
    intro t
    rw [← hf t, show (fun s : ℝ => F (s : AddCircle (2*Real.pi))) =
      Complex.ofRealCLM ∘ familyVariation R from funext hF]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (familyVariation_differentiable (hR t)).hasDerivAt
  · apply weakToroidalDerivative_of_hasDerivAt
    intro t
    rw [← hg t, show (fun s : ℝ => G (s : AddCircle (2*Real.pi))) =
      Complex.ofRealCLM ∘ familyVariation Z from funext hG]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (familyVariation_differentiable (hZ t)).hasDerivAt

/-- The local vacuum inequalities for an actual Euclidean equilibrium
family whose variation has the indicated cylindrical trace representation.
The two axis equations are consequences of exact tangency. The radial
displacement used off-axis is required to solve the magnetic-label
transport row, and the variation of strength at fixed labels is the
Eulerian angular field plus advection at that displacement. -/
theorem vacuum_bounds_of_periodic_family_of_modalRegular (m : ℤ) (hm : 2 ≤ m.natAbs)
    (B : ℝ × Vec3 ℝ → Vec3 ℝ)
    (A : Fin 3 → Transverse → ToroidalTrace) (ηR ηZ : ToroidalTrace)
    (hB : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      ContDiffAt ℝ 2 B (0,p) ∧
        ∀ᶠ δ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧ divergence (fun q => B (δ,q)) p = 0)
    (hMode4 : ContDiffAt ℝ 4 (traceMode m (A 2)) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ w : Transverse in 𝓝 0, ∀ (j : Fin 3) (t : ℝ),
      A j w (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) j (transverseSlice t w) : ℂ))
    (hAxisR : WeakToroidalDerivative ηR (A 0 0))
    (hAxisZ : WeakToroidalDerivative ηZ (A 1 0))
    {a g : Transverse → ℂ}
    (hRadialTransport : ∀ᶠ w in 𝓝 0, ((m : ℂ)*Complex.I) * a w =
      (meridionalRadius w : ℂ)^2 * traceMode m (A 0) w)
    (hFixedStrength : ∀ᶠ w in 𝓝 0,
      g w = traceMode m (A 2) w / (meridionalRadius w : ℂ) - a w / (meridionalRadius w : ℂ)^2)
    (h0 : diskCoeff (complexDiskTaylor g 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor g 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor g 3) 0 1 = 0) :
    let x := (m : ℝ)^2
    let F := fourierCoefficientCLM m ηR
    let G := fourierCoefficientCLM m ηZ
    let γ := diskStrengthJet (complexDiskTaylor g 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace γ)) ∧
    (γ.g11 = 0 → x*(x-1)*‖G‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace γ))) ∧
    optimalSq x F G ≤ rmsSq (quadraticTrace γ) + rmsSq (cubicTrace γ) := by
  let x := (m : ℝ)^2
  let d := (m : ℂ)*Complex.I
  let V := fun w => traceMode m (A 2) w / d
  have hm0 : m ≠ 0 := by omega
  have hd : d ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) Complex.I_ne_zero
  have hf : d^2 = -(x : ℂ) := by
    dsimp [d,x]
    rw [mul_pow, Complex.I_sq, Complex.ofReal_pow]
    push_cast
    ring
  have hxZ : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hm)
  have hx : 4 ≤ x := by
    dsimp [x]
    norm_num at hxZ
    exact_mod_cast hxZ
  have hvac : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      DifferentiableAt ℝ (eulerianVariation B) p ∧ curl (eulerianVariation B) p = 0 ∧
        divergence (eulerianVariation B) p = 0 := by
    filter_upwards [hB] with w hw
    intro t
    exact ⟨familyVariation_differentiable (hw t).1, vacuumEulerianVariation (hw t).1 (hw t).2⟩
  have hp := modalPotential_of_periodic_vacuum_of_modalRegular m hm0 A hMode4 hA hLift hvac
  change ContDiffAt ℝ 4 V 0 ∧ meridionalPartial V 0 =ᶠ[𝓝 0] traceMode m (A 0) ∧
    meridionalPartial V 1 =ᶠ[𝓝 0] traceMode m (A 1) ∧ complexModalEquation x V =ᶠ[𝓝 0] 0 at hp
  obtain ⟨hV,hV_R,hV_Z,hPDE⟩ := hp
  have hAxisR' := fourierCoeff_weakToroidalDerivative hAxisR m
  have hAxisZ' := fourierCoeff_weakToroidalDerivative hAxisZ m
  rw [angularMultiplier] at hAxisR' hAxisZ'
  have hF : meridionalPartial V 0 0 / d = fourierCoefficientCLM m ηR := by
    apply (div_eq_iff hd).2
    rw [hV_R.self_of_nhds]
    exact hAxisR'.trans (mul_comm d (fourierCoeff (ηR : AddCircle (2*Real.pi) → ℂ) m))
  have hG : meridionalPartial V 1 0 / d = fourierCoefficientCLM m ηZ := by
    apply (div_eq_iff hd).2
    rw [hV_Z.self_of_nhds]
    exact hAxisZ'.trans (mul_comm d (fourierCoeff (ηZ : AddCircle (2*Real.pi) → ℂ) m))
  have hTr : (fun w => d*a w) =ᶠ[𝓝 0]
      fun w => (meridionalRadius w : ℂ)^2 * meridionalPartial V 0 w := by
    filter_upwards [hRadialTransport,hV_R] with w h1 h2
    rwa [h2]
  have hField : g =ᶠ[𝓝 0] unnormalizedModalStrength d x V := by
    have hh := modalStrength_of_transport d x hd hf hTr
    filter_upwards [hFixedStrength, hh] with w h1 h2
    change d*V w / (meridionalRadius w : ℂ) - a w / (meridionalRadius w : ℂ)^2 =
      unnormalizedModalStrength d x V w at h2
    have he : d * V w = traceMode m (A 2) w := by
      change d * (traceMode m (A 2) w / d) = traceMode m (A 2) w
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd]
    rwa [← h2, he]
  have hg := complexDiskTaylor_congr hField 3
  have h := vacuum_bounds_of_modalPotential d x hd hx hV hPDE
    ((congrArg (fun p => diskCoeff p 0 0) hg).symm.trans h0)
    ((congrArg (fun p => diskCoeff p 1 0) hg).symm.trans h1)
    ((congrArg (fun p => diskCoeff p 0 1) hg).symm.trans h2)
  dsimp only at h ⊢
  simpa only [hF,hG, ← hg] using h

/-- The vacuum bounds when the regularity is supplied by the angular trace. -/
theorem vacuum_bounds_of_periodic_family (m : ℤ) (hm : 2 ≤ m.natAbs)
    (B : ℝ × Vec3 ℝ → Vec3 ℝ)
    (A : Fin 3 → Transverse → ToroidalTrace) (ηR ηZ : ToroidalTrace)
    (hB : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      ContDiffAt ℝ 2 B (0,p) ∧
        ∀ᶠ δ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧ divergence (fun q => B (δ,q)) p = 0)
    (hA4 : ContDiffAt ℝ 4 (A 2) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ w : Transverse in 𝓝 0, ∀ (j : Fin 3) (t : ℝ),
      A j w (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) j (transverseSlice t w) : ℂ))
    (hAxisR : WeakToroidalDerivative ηR (A 0 0))
    (hAxisZ : WeakToroidalDerivative ηZ (A 1 0))
    {a g : Transverse → ℂ}
    (hRadialTransport : ∀ᶠ w in 𝓝 0, ((m : ℂ)*Complex.I) * a w =
      (meridionalRadius w : ℂ)^2 * traceMode m (A 0) w)
    (hFixedStrength : ∀ᶠ w in 𝓝 0,
      g w = traceMode m (A 2) w / (meridionalRadius w : ℂ) - a w / (meridionalRadius w : ℂ)^2)
    (h0 : diskCoeff (complexDiskTaylor g 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor g 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor g 3) 0 1 = 0) :
    let x := (m : ℝ)^2
    let F := fourierCoefficientCLM m ηR
    let G := fourierCoefficientCLM m ηZ
    let γ := diskStrengthJet (complexDiskTaylor g 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace γ)) ∧
    (γ.g11 = 0 → x*(x-1)*‖G‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace γ))) ∧
    optimalSq x F G ≤ rmsSq (quadraticTrace γ) + rmsSq (cubicTrace γ) :=
  vacuum_bounds_of_periodic_family_of_modalRegular m hm B A ηR ηZ hB (traceMode_smooth m hA4)
    hA hLift hAxisR hAxisZ hRadialTransport hFixedStrength h0 h1 h2

/-- Theorem 2's inequalities with displacements obtained from an actual
family of magnetic axes in geometric angle. The cylindrical trace
representations and the off-axis transport and strength identifications
are explicit inputs. -/
theorem vacuum_bounds_of_periodic_tangent_family_of_modalRegular (m : ℤ) (hm : 2 ≤ m.natAbs)
    (B : ℝ × Vec3 ℝ → Vec3 ℝ)
    (A : Fin 3 → Transverse → ToroidalTrace) (ηR ηZ : ToroidalTrace)
    (R Z : ℝ × ℝ → ℝ)
    (hB : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      ContDiffAt ℝ 2 B (0,p) ∧
        ∀ᶠ δ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧ divergence (fun q => B (δ,q)) p = 0)
    (hMode4 : ContDiffAt ℝ 4 (traceMode m (A 2)) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ w : Transverse in 𝓝 0, ∀ (j : Fin 3) (t : ℝ),
      A j w (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) j (transverseSlice t w) : ℂ))
    (hR : ∀ t, ContDiffAt ℝ 2 R (0,t)) (hZ : ∀ t, ContDiffAt ℝ 2 Z (0,t))
    (hR0 : ∀ t, R (0,t) = 1) (hZ0 : ∀ t, Z (0,t) = 0)
    (hBase : ∀ t, ∀ᶠ δ in 𝓝 0, B (0,circularLinePosition R Z δ t) =
      (R (δ,t))⁻¹ • circleTangent t)
    (hTangency : ∀ t, ∀ᶠ δ in 𝓝 0, ∃ χ : ℝ, deriv (circularLinePosition R Z δ) t =
      χ • B (δ,circularLinePosition R Z δ t))
    (hηR : ∀ t : ℝ, ηR (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation R t))
    (hηZ : ∀ t : ℝ, ηZ (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation Z t))
    {a g : Transverse → ℂ}
    (hRadialTransport : ∀ᶠ w in 𝓝 0, ((m : ℂ)*Complex.I) * a w =
      (meridionalRadius w : ℂ)^2 * traceMode m (A 0) w)
    (hFixedStrength : ∀ᶠ w in 𝓝 0,
      g w = traceMode m (A 2) w / (meridionalRadius w : ℂ) - a w / (meridionalRadius w : ℂ)^2)
    (h0 : diskCoeff (complexDiskTaylor g 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor g 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor g 3) 0 1 = 0) :
    let x := (m : ℝ)^2
    let F := fourierCoefficientCLM m ηR
    let G := fourierCoefficientCLM m ηZ
    let γ := diskStrengthJet (complexDiskTaylor g 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace γ)) ∧
    (γ.g11 = 0 → x*(x-1)*‖G‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace γ))) ∧
    optimalSq x F G ≤ rmsSq (quadraticTrace γ) + rmsSq (cubicTrace γ) := by
  have hB0 (t : ℝ) : DifferentiableAt ℝ B (0,circularLinePosition R Z 0 t) := by
    have hq : circularLinePosition R Z 0 t = centeredCylindricalChart (transverseSlice t 0) := by
      rw [transverseSlice_coordinates]
      unfold circularLinePosition centeredCylindricalChart
      rw [hR0,hZ0]
      ext i
      fin_cases i <;> simp [circleRadial]
    rw [hq]
    exact (hB.self_of_nhds t).1.differentiableAt (by norm_num)
  obtain ⟨hAxisR,hAxisZ⟩ := weak_axisDisplacement_of_tangency A ηR ηZ hR hZ hR0 hZ0 hB0
    hBase hTangency hLift.self_of_nhds hηR hηZ
  exact vacuum_bounds_of_periodic_family_of_modalRegular m hm B A ηR ηZ hB hMode4 hA hLift hAxisR hAxisZ
    hRadialTransport hFixedStrength h0 h1 h2

/-- The tangent-axis vacuum bounds when regularity is supplied by the angular trace. -/
theorem vacuum_bounds_of_periodic_tangent_family (m : ℤ) (hm : 2 ≤ m.natAbs)
    (B : ℝ × Vec3 ℝ → Vec3 ℝ)
    (A : Fin 3 → Transverse → ToroidalTrace) (ηR ηZ : ToroidalTrace)
    (R Z : ℝ × ℝ → ℝ)
    (hB : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      ContDiffAt ℝ 2 B (0,p) ∧
        ∀ᶠ δ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧ divergence (fun q => B (δ,q)) p = 0)
    (hA4 : ContDiffAt ℝ 4 (A 2) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ w : Transverse in 𝓝 0, ∀ (j : Fin 3) (t : ℝ),
      A j w (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) j (transverseSlice t w) : ℂ))
    (hR : ∀ t, ContDiffAt ℝ 2 R (0,t)) (hZ : ∀ t, ContDiffAt ℝ 2 Z (0,t))
    (hR0 : ∀ t, R (0,t) = 1) (hZ0 : ∀ t, Z (0,t) = 0)
    (hBase : ∀ t, ∀ᶠ δ in 𝓝 0, B (0,circularLinePosition R Z δ t) =
      (R (δ,t))⁻¹ • circleTangent t)
    (hTangency : ∀ t, ∀ᶠ δ in 𝓝 0, ∃ χ : ℝ, deriv (circularLinePosition R Z δ) t =
      χ • B (δ,circularLinePosition R Z δ t))
    (hηR : ∀ t : ℝ, ηR (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation R t))
    (hηZ : ∀ t : ℝ, ηZ (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation Z t))
    {a g : Transverse → ℂ}
    (hRadialTransport : ∀ᶠ w in 𝓝 0, ((m : ℂ)*Complex.I) * a w =
      (meridionalRadius w : ℂ)^2 * traceMode m (A 0) w)
    (hFixedStrength : ∀ᶠ w in 𝓝 0,
      g w = traceMode m (A 2) w / (meridionalRadius w : ℂ) - a w / (meridionalRadius w : ℂ)^2)
    (h0 : diskCoeff (complexDiskTaylor g 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor g 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor g 3) 0 1 = 0) :
    let x := (m : ℝ)^2
    let F := fourierCoefficientCLM m ηR
    let G := fourierCoefficientCLM m ηZ
    let γ := diskStrengthJet (complexDiskTaylor g 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace γ)) ∧
    (γ.g11 = 0 → x*(x-1)*‖G‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace γ))) ∧
    optimalSq x F G ≤ rmsSq (quadraticTrace γ) + rmsSq (cubicTrace γ) :=
  vacuum_bounds_of_periodic_tangent_family_of_modalRegular m hm B A ηR ηZ R Z hB
    (traceMode_smooth m hA4) hA hLift hR hZ hR0 hZ0 hBase hTangency hηR hηZ
    hRadialTransport hFixedStrength h0 h1 h2

end
end GarrenBoozer.Vacuum
