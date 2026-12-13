import GarrenBoozer.Vacuum.BoozerPitchProjection
import GarrenBoozer.Vacuum.ModalPotentialRegularity

open Filter Topology

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix AddCircle

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Projected contravariant equation for a fixed transverse label in a
geometric-angle chart, with the correction from the varying pitch. -/
structure RadialPitchAt (B : ℝ × Vec3 ℝ → Vec3 ℝ) (w : Transverse)
    (R Z scale poloidal : ℝ × ℝ → ℝ) (pitch : ℝ → ℝ) (pitchVariation : ℝ)
    (referenceSection : Transverse → ℝ → ℝ) (profile : Transverse → ℝ) (v : Transverse) : Prop where
  pitchDerivative : HasDerivAt pitch pitchVariation 0
  pitchReference : pitch 0 = 0
  scaleRegular : ∀ t, DifferentiableAt ℝ (fun δ => scale (δ,t)) 0
  scaleReference : ∀ t, scale (0,t) = (meridionalRadius w)^2
  poloidalRegular : ∀ t, DifferentiableAt ℝ (fun δ => poloidal (δ,t)) 0
  poloidalReference : ∀ t, poloidal (0,t) = fderiv ℝ (fun a => referenceSection a t) w v
  sectionReference : ∀ t, (fun a => referenceSection a t) =ᶠ[𝓝 w] profile
  projectedEquation : ∀ t, ∀ᶠ δ in 𝓝 0,
    deriv (fun σ => R (δ,σ)) t + pitch δ * poloidal (δ,t) =
      scale (δ,t) * (B (δ,circularLinePosition R Z δ t) ⬝ᵥ circleRadial t)

/-- The radial transport equation in a nonzero Fourier mode follows from
periodic fixed-coordinate displacements and the projected pitch equation. -/
theorem modal_radialTransport_of_fixedCoordinate_pitch (m : ℤ) (hm : m ≠ 0)
    (B : ℝ × Vec3 ℝ → Vec3 ℝ) (A : Fin 3 → Transverse → ToroidalTrace) (w : Transverse)
    (R Z : ℝ × ℝ → ℝ) (D : ToroidalTrace)
    {scale poloidal : ℝ × ℝ → ℝ} {pitch : ℝ → ℝ} {pitchVariation : ℝ}
    {referenceSection : Transverse → ℝ → ℝ} {profile : Transverse → ℝ} {v : Transverse}
    (hPitch : RadialPitchAt B w R Z scale poloidal pitch pitchVariation referenceSection profile v)
    (hR : ∀ t, ContDiffAt ℝ 2 R (0,t)) (hZ : ∀ t, ContDiffAt ℝ 2 Z (0,t))
    (hR0 : ∀ t, R (0,t) = meridionalRadius w) (hZ0 : ∀ t, Z (0,t) = w 1)
    (hB : ∀ t, DifferentiableAt ℝ B (0,circularLinePosition R Z 0 t))
    (hBase : ∀ t, ∀ᶠ δ in 𝓝 0, B (0,circularLinePosition R Z δ t) =
      (R (δ,t))⁻¹ • circleTangent t)
    (hA : ∀ t : ℝ, A 0 w (t : AddCircle (2*Real.pi)) =
      (cylindricalCovectorComponent (eulerianVariation B) 0 (transverseSlice t w) : ℂ))
    (hD : ∀ t : ℝ, D (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation R t)) :
    ((m : ℂ)*Complex.I) * fourierCoefficientCLM m D =
      (meridionalRadius w : ℂ)^2 * traceMode m (A 0) w := by
  let component := fun (p : ℝ × ℝ) => B (p.1,circularLinePosition R Z p.1 p.2) ⬝ᵥ circleRadial p.2
  have hZero (t : ℝ) : (fun δ => B (0,circularLinePosition R Z δ t) ⬝ᵥ circleRadial t) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hBase t] with δ hd
    rw [hd,smul_dotProduct]
    have hz : circleTangent t ⬝ᵥ circleRadial t = 0 := by
      simp [circleTangent,circleRadial,dotProduct,Fin.sum_univ_three]
      ring
    simp [hz]
  have hDeriv (t : ℝ) : ∃ a : ℝ, HasDerivAt (fun δ => component (δ,t)) a 0 ∧
      (a : ℂ) = A 0 w (t : AddCircle (2 * Real.pi)) := by
    let q := fun δ => circularLinePosition R Z δ t
    have hρ := hasDerivAt_familyVariation ((hR t).differentiableAt (by norm_num))
    have hζ := hasDerivAt_familyVariation ((hZ t).differentiableAt (by norm_num))
    have hq : DifferentiableAt ℝ q 0 := (hρ.differentiableAt.smul_const (circleRadial t)).add
      (hζ.differentiableAt.smul_const (basisPhi : Vec3 ℝ))
    refine ⟨_, projectedVariation_of_stationary_zero (circleRadial t) (hB t) hq (hZero t),?_⟩
    rw [hA,(cylindricalCovector_meridional _ _).1,
      linePosition_circleReference w t R Z (hR0 t) (hZ0 t), transverseSlice_coordinates]
    rfl
  have hDmode := fourierCoeff_fixedCoordinate_pitch (X := R) (fieldComponent := component)
    hm D (A 0 w) hR hDeriv (fun t => (hZero t).self_of_nhds)
    hPitch.scaleRegular hPitch.scaleReference hPitch.pitchDerivative hPitch.pitchReference
    hPitch.poloidalRegular hPitch.poloidalReference hPitch.sectionReference hPitch.projectedEquation hD
  let L := (fourierCoefficientCLM m : ToroidalTrace →L[ℂ] ℂ).restrictScalars ℝ
  change L ((meridionalRadius w)^2 • A 0 w) = ((m : ℂ)*Complex.I) * L D at hDmode
  rw [map_smul,Complex.real_smul,Complex.ofReal_pow] at hDmode
  exact hDmode.symm

/-- Periodic fixed-coordinate paths provide the measured strength and
first-order displacement traces, and satisfy a projected pitch equation. -/
structure CylindricalFixedCoordinatesAt (B : ℝ × Vec3 ℝ → Vec3 ℝ) (w : Transverse)
    (R Z : ℝ × ℝ → ℝ) (D S : ToroidalTrace) : Prop where
  positiveRadius : 0 < meridionalRadius w
  radialRegular : ∀ t, ContDiffAt ℝ 2 R (0,t)
  verticalRegular : ∀ t, ContDiffAt ℝ 2 Z (0,t)
  radialReference : ∀ t, R (0,t) = meridionalRadius w
  verticalReference : ∀ t, Z (0,t) = w 1
  referenceField : ∀ t, ∀ᶠ δ in 𝓝 0, B (0,circularLinePosition R Z δ t) =
    (R (δ,t))⁻¹ • circleTangent t
  radialPitch : ∃ scale poloidal pitch pitchVariation referenceSection profile v,
    RadialPitchAt B w R Z scale poloidal pitch pitchVariation referenceSection profile v
  radialTrace : ∀ t : ℝ, D (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation R t)
  strengthTrace : ∀ t : ℝ, S (t : AddCircle (2*Real.pi)) =
    Complex.ofReal (deriv (fun δ => measuredLineStrength B R Z δ t) 0)

/-- The manuscript vacuum bounds from an actual Euclidean vacuum family,
periodic cylindrical traces, a tangent axis and periodic fixed-coordinate
off-axis data. The projected pitch equation can be used locally, with no
periodicity hypothesis on the off-axis magnetic field lines. -/
theorem vacuum_bounds_of_periodic_fixedCoordinate_family_of_modalRegular (m : ℤ) (hm : 2 ≤ m.natAbs)
    (B : ℝ × Vec3 ℝ → Vec3 ℝ) (A : Fin 3 → Transverse → ToroidalTrace)
    (R Z : Transverse → ℝ × ℝ → ℝ) (D S : Transverse → ToroidalTrace) (G : ToroidalTrace)
    (hB : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      ContDiffAt ℝ 2 B (0,p) ∧
        ∀ᶠ δ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧ divergence (fun q => B (δ,q)) p = 0)
    (hMode4 : ContDiffAt ℝ 4 (traceMode m (A 2)) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ w : Transverse in 𝓝 0, ∀ (j : Fin 3) (t : ℝ),
      A j w (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) j (transverseSlice t w) : ℂ))
    (hLabels : ∀ᶠ w : Transverse in 𝓝 0, CylindricalFixedCoordinatesAt B w (R w) (Z w) (D w) (S w))
    (hAxisTangency : ∀ t, ∀ᶠ δ in 𝓝 0, ∃ χ : ℝ, deriv (circularLinePosition (R 0) (Z 0) δ) t =
      χ • B (δ,circularLinePosition (R 0) (Z 0) δ t))
    (hG : ∀ t : ℝ, G (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation (Z 0) t))
    (h0 : diskCoeff (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3) 0 1 = 0) :
    let x := (m : ℝ)^2
    let F := fourierCoefficientCLM m (D 0)
    let Gm := fourierCoefficientCLM m G
    let g := diskStrengthJet (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖Gm‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x F Gm ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) := by
  let a := fun w => fourierCoefficientCLM m (D w)
  let g := fun w => fourierCoefficientCLM m (S w)
  have hm0 : m ≠ 0 := by
    intro h
    simp [h] at hm
  have hMode : ∀ᶠ w in 𝓝 0,
      ((m : ℂ)*Complex.I) * a w = (meridionalRadius w : ℂ)^2 * traceMode m (A 0) w ∧
      g w = traceMode m (A 2) w / (meridionalRadius w : ℂ) - a w / (meridionalRadius w : ℂ)^2 := by
    filter_upwards [hB,hLift,hLabels] with w hb hl hLabel
    have hDiff (t : ℝ) : DifferentiableAt ℝ B (0,circularLinePosition (R w) (Z w) 0 t) := by
      rw [linePosition_circleReference w t (R w) (Z w) (hLabel.radialReference t) (hLabel.verticalReference t)]
      exact (hb t).1.differentiableAt (by norm_num)
    obtain ⟨scale,poloidal,pitch,pitchVariation,referenceSection,profile,v,hPitch⟩ := hLabel.radialPitch
    refine ⟨modal_radialTransport_of_fixedCoordinate_pitch m hm0 B A w (R w) (Z w) (D w)
      hPitch hLabel.radialRegular hLabel.verticalRegular hLabel.radialReference
      hLabel.verticalReference hDiff hLabel.referenceField (hl 0) hLabel.radialTrace,?_⟩
    have he := angular_strength_of_cylindrical_label B A w (R w) (Z w) (D w) (S w)
      hLabel.positiveRadius hLabel.radialRegular hLabel.verticalRegular hLabel.radialReference
      hLabel.verticalReference hDiff hLabel.referenceField hl hLabel.radialTrace hLabel.strengthTrace
    let L := (fourierCoefficientCLM m : ToroidalTrace →L[ℂ] ℂ).restrictScalars ℝ
    have h := congrArg L he
    rw [map_sub,map_smul,map_smul] at h
    change L (S w) = L (A 2 w) / (meridionalRadius w : ℂ) - L (D w) / (meridionalRadius w : ℂ)^2
    simpa only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,← div_eq_inv_mul] using h
  have hAxis := hLabels.self_of_nhds
  exact vacuum_bounds_of_periodic_tangent_family_of_modalRegular m hm B A (D 0) G (R 0) (Z 0)
    hB hMode4 hA hLift hAxis.radialRegular hAxis.verticalRegular
    (fun t => by rw [hAxis.radialReference]; simp [meridionalRadius]) hAxis.verticalReference
    hAxis.referenceField hAxisTangency hAxis.radialTrace hG
    (hMode.mono (fun _ h => h.1)) (hMode.mono (fun _ h => h.2)) h0 h1 h2

/-- The fixed-coordinate bounds when regularity is supplied by the angular trace. -/
theorem vacuum_bounds_of_periodic_fixedCoordinate_family (m : ℤ) (hm : 2 ≤ m.natAbs)
    (B : ℝ × Vec3 ℝ → Vec3 ℝ) (A : Fin 3 → Transverse → ToroidalTrace)
    (R Z : Transverse → ℝ × ℝ → ℝ) (D S : Transverse → ToroidalTrace) (G : ToroidalTrace)
    (hB : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      ContDiffAt ℝ 2 B (0,p) ∧
        ∀ᶠ δ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧ divergence (fun q => B (δ,q)) p = 0)
    (hA4 : ContDiffAt ℝ 4 (A 2) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ w : Transverse in 𝓝 0, ∀ (j : Fin 3) (t : ℝ),
      A j w (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) j (transverseSlice t w) : ℂ))
    (hLabels : ∀ᶠ w : Transverse in 𝓝 0, CylindricalFixedCoordinatesAt B w (R w) (Z w) (D w) (S w))
    (hAxisTangency : ∀ t, ∀ᶠ δ in 𝓝 0, ∃ χ : ℝ, deriv (circularLinePosition (R 0) (Z 0) δ) t =
      χ • B (δ,circularLinePosition (R 0) (Z 0) δ t))
    (hG : ∀ t : ℝ, G (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation (Z 0) t))
    (h0 : diskCoeff (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3) 0 1 = 0) :
    let x := (m : ℝ)^2
    let F := fourierCoefficientCLM m (D 0)
    let Gm := fourierCoefficientCLM m G
    let g := diskStrengthJet (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖Gm‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x F Gm ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) :=
  vacuum_bounds_of_periodic_fixedCoordinate_family_of_modalRegular m hm B A R Z D S G hB (traceMode_smooth m hA4) hA hLift
    hLabels hAxisTangency hG h0 h1 h2

/-- The fixed-coordinate bounds using only third-order meridional modal
regularity and first derivatives of the actual angular traces. -/
theorem vacuum_bounds_of_periodic_fixedCoordinate_family_of_meridional_regular (m : ℤ) (hm : 2 ≤ m.natAbs)
    (B : ℝ × Vec3 ℝ → Vec3 ℝ) (A : Fin 3 → Transverse → ToroidalTrace)
    (R Z : Transverse → ℝ × ℝ → ℝ) (D S : Transverse → ToroidalTrace) (G : ToroidalTrace)
    (hB : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      ContDiffAt ℝ 2 B (0,p) ∧
        ∀ᶠ δ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧ divergence (fun q => B (δ,q)) p = 0)
    (hMerid : ∀ i : Fin 2, ContDiffAt ℝ 3 (traceMode m (A i.castSucc)) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ w : Transverse in 𝓝 0, ∀ (j : Fin 3) (t : ℝ),
      A j w (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) j (transverseSlice t w) : ℂ))
    (hLabels : ∀ᶠ w : Transverse in 𝓝 0, CylindricalFixedCoordinatesAt B w (R w) (Z w) (D w) (S w))
    (hAxisTangency : ∀ t, ∀ᶠ δ in 𝓝 0, ∃ χ : ℝ, deriv (circularLinePosition (R 0) (Z 0) δ) t =
      χ • B (δ,circularLinePosition (R 0) (Z 0) δ t))
    (hG : ∀ t : ℝ, G (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation (Z 0) t))
    (h0 : diskCoeff (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3) 0 1 = 0) :
    let x := (m : ℝ)^2
    let F := fourierCoefficientCLM m (D 0)
    let Gm := fourierCoefficientCLM m G
    let g := diskStrengthJet (complexDiskTaylor (fun w => fourierCoefficientCLM m (S w)) 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖Gm‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x F Gm ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) := by
  have hCurrentFree : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      DifferentiableAt ℝ (eulerianVariation B) p ∧ curl (eulerianVariation B) p = 0 := by
    filter_upwards [hB] with w hw t
    exact ⟨familyVariation_differentiable (hw t).1, (vacuumEulerianVariation (hw t).1 (hw t).2).1⟩
  have hMode4 := angularMode_regular_of_meridional A hMerid (hA.mono (fun _ h => h 2)) hLift hCurrentFree
  exact vacuum_bounds_of_periodic_fixedCoordinate_family_of_modalRegular m hm B A R Z D S G
    hB hMode4 hA hLift hLabels hAxisTangency hG h0 h1 h2

end GarrenBoozer.Vacuum
