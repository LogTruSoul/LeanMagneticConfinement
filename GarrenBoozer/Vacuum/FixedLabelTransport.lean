import GarrenBoozer.Vacuum.PeriodicVacuumBounds

/-! Transport and fixed-label advection of an actual line tracked through
a geometric toroidal angle. -/

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Filter AddCircle Matrix
open scoped Topology

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable section

/-- The Euclidean magnetic strength along a tracked magnetic line. -/
def measuredLineStrength (B : ℝ × Vec3 ℝ → Vec3 ℝ) (R Z : ℝ × ℝ → ℝ)
    (δ t : ℝ) : ℝ :=
  let v := B (δ,circularLinePosition R Z δ t)
  Real.sqrt (v ⬝ᵥ v)

theorem linePosition_circleReference (w : Transverse) (t : ℝ)
    (R Z : ℝ × ℝ → ℝ) (hR0 : R (0,t) = meridionalRadius w) (hZ0 : Z (0,t) = w 1) :
    circularLinePosition R Z 0 t = centeredCylindricalChart (transverseSlice t w) := by
  rw [transverseSlice_coordinates]
  unfold circularLinePosition centeredCylindricalChart
  rw [hR0,hZ0]
  ext i
  fin_cases i <;> simp [circleRadial, basisPhi, meridionalRadius]

/-- The actual strength variation in a geometric-angle chart is the
Eulerian toroidal component plus radial advection of the reference field.
The fixed transverse coordinate paths are allowed to cross field lines. -/
theorem angular_strength_of_cylindrical_label
    (B : ℝ × Vec3 ℝ → Vec3 ℝ) (A : Fin 3 → Transverse → ToroidalTrace) (w : Transverse)
    (R Z : ℝ × ℝ → ℝ) (D S : ToroidalTrace) (hPos : 0 < meridionalRadius w)
    (hR : ∀ t, ContDiffAt ℝ 2 R (0,t)) (hZ : ∀ t, ContDiffAt ℝ 2 Z (0,t))
    (hR0 : ∀ t, R (0,t) = meridionalRadius w) (hZ0 : ∀ t, Z (0,t) = w 1)
    (hB : ∀ t, DifferentiableAt ℝ B (0,circularLinePosition R Z 0 t))
    (hBase : ∀ t, ∀ᶠ δ in 𝓝 0, B (0,circularLinePosition R Z δ t) =
      (R (δ,t))⁻¹ • circleTangent t)
    (hA : ∀ (j : Fin 3) (t : ℝ), A j w (t : AddCircle (2*Real.pi)) =
      (cylindricalCovectorComponent (eulerianVariation B) j (transverseSlice t w) : ℂ))
    (hD : ∀ t : ℝ, D (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation R t))
    (hS : ∀ t : ℝ, S (t : AddCircle (2*Real.pi)) =
      Complex.ofReal (deriv (fun δ => measuredLineStrength B R Z δ t) 0)) :
    S = (meridionalRadius w)⁻¹ • A 2 w - ((meridionalRadius w)^2)⁻¹ • D := by
  let r := meridionalRadius w
  have hq (t : ℝ) : circularLinePosition R Z 0 t =
      centeredCylindricalChart (transverseSlice t w) :=
    linePosition_circleReference w t R Z (hR0 t) (hZ0 t)
  ext θ
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
  let q := fun δ => circularLinePosition R Z δ t
  let ρ := fun δ => R (δ,t)
  have hρ : DifferentiableAt ℝ ρ 0 := by
    have hSlice : DifferentiableAt ℝ (fun δ : ℝ => (δ,t)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const t)
    exact ((hR t).differentiableAt (by norm_num)).comp 0 hSlice
  have hζ : DifferentiableAt ℝ (fun δ => Z (δ,t)) 0 := by
    have hSlice : DifferentiableAt ℝ (fun δ : ℝ => (δ,t)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const t)
    exact ((hZ t).differentiableAt (by norm_num)).comp 0 hSlice
  have hqd : DifferentiableAt ℝ q 0 :=
    (hρ.smul_const (circleRadial t)).add (hζ.smul_const (basisPhi : Vec3 ℝ))
  have hρpos : 0 < ρ 0 := by
    change 0 < R (0,t)
    rwa [hR0 t]
  have hMeasured := (strengthVariation_of_toroidal_reference t (hB t) hqd hρ hρpos (hBase t)).deriv
  change deriv (fun δ => measuredLineStrength B R Z δ t) 0 = _ at hMeasured
  have hρd : deriv ρ 0 = familyVariation R t :=
    (hasDerivAt_familyVariation ((hR t).differentiableAt (by norm_num))).deriv
  change S (t : AddCircle (2*Real.pi)) =
    (r⁻¹ • A 2 w - (r^2)⁻¹ • D : ToroidalTrace) (t : AddCircle (2*Real.pi))
  have hq0 : q 0 = centeredCylindricalChart (transverseSlice t w) := hq t
  have hρ0 : ρ 0 = r := hR0 t
  rw [hS t, hMeasured, hρd, hq0, hρ0]
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, hA 2 t, hD t,
    cylindricalCovector_azimuthal, transverseSlice_coordinates, Complex.real_smul]
  change _ = Complex.ofReal (r⁻¹) * Complex.ofReal (r * (eulerianVariation B
      (centeredCylindricalChart ![w 0,w 1,t]) ⬝ᵥ circleTangent t)) -
    Complex.ofReal ((r^2)⁻¹) * Complex.ofReal (familyVariation R t)
  push_cast
  have hRc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPos.ne'
  field_simp [hRc]

set_option maxHeartbeats 500000 in
/-- The actual line motion determines the weak radial transport equation.
The actual strength variation along that line is the Eulerian toroidal
component plus radial advection of the reference field. -/
theorem angular_transport_and_strength_of_line_tangency
    (B : ℝ × Vec3 ℝ → Vec3 ℝ) (A : Fin 3 → Transverse → ToroidalTrace) (w : Transverse)
    (R Z : ℝ × ℝ → ℝ) (D S : ToroidalTrace)
    (hPos : 0 < meridionalRadius w)
    (hR : ∀ t, ContDiffAt ℝ 2 R (0,t)) (hZ : ∀ t, ContDiffAt ℝ 2 Z (0,t))
    (hR0 : ∀ t, R (0,t) = meridionalRadius w) (hZ0 : ∀ t, Z (0,t) = w 1)
    (hB : ∀ t, DifferentiableAt ℝ B (0,circularLinePosition R Z 0 t))
    (hBase : ∀ t, ∀ᶠ δ in 𝓝 0, B (0,circularLinePosition R Z δ t) =
      (R (δ,t))⁻¹ • circleTangent t)
    (hTangency : ∀ t, ∀ᶠ δ in 𝓝 0, ∃ χ : ℝ, deriv (circularLinePosition R Z δ) t =
      χ • B (δ,circularLinePosition R Z δ t))
    (hA : ∀ (j : Fin 3) (t : ℝ), A j w (t : AddCircle (2*Real.pi)) =
      (cylindricalCovectorComponent (eulerianVariation B) j (transverseSlice t w) : ℂ))
    (hD : ∀ t : ℝ, D (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation R t))
    (hS : ∀ t : ℝ, S (t : AddCircle (2*Real.pi)) =
      Complex.ofReal (deriv (fun δ => measuredLineStrength B R Z δ t) 0)) :
    WeakToroidalDerivative D ((meridionalRadius w)^2 • A 0 w) ∧
      S = (meridionalRadius w)⁻¹ • A 2 w - ((meridionalRadius w)^2)⁻¹ • D := by
  let r := meridionalRadius w
  have hq (t : ℝ) : circularLinePosition R Z 0 t =
      centeredCylindricalChart (transverseSlice t w) :=
    linePosition_circleReference w t R Z (hR0 t) (hZ0 t)
  refine ⟨weakToroidalDerivative_of_hasDerivAt D (r^2 • A 0 w) ?_, ?_⟩
  ·
    intro t
    have hv := (vacuumLineDisplacements_of_tangency t (hR t) (hZ t)
      (by rw [hR0]; exact hPos.ne') (hB t) (hBase t) (hTangency t)).1
    have he : Complex.ofReal (deriv (familyVariation R) t) =
        (r^2 • A 0 w : ToroidalTrace) (t : AddCircle (2*Real.pi)) := by
      rw [hv, ContinuousMap.smul_apply, Complex.real_smul, hA 0 t,
        (cylindricalCovector_meridional _ _).1, hq, transverseSlice_coordinates,
        hR0 t, Complex.ofReal_mul]
      rfl
    rw [← he, show (fun s : ℝ => D (s : AddCircle (2*Real.pi))) =
      Complex.ofRealCLM ∘ familyVariation R from funext hD]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (familyVariation_differentiable (hR t)).hasDerivAt
  · exact angular_strength_of_cylindrical_label B A w R Z D S hPos hR hZ hR0 hZ0
      hB hBase hA hD hS

/-- Fourier projection of the measured displacement and strength identities
at one label, in the form required by the vacuum family bounds. -/
theorem modal_transport_and_strength_of_angular (m : ℤ)
    (A : Fin 3 → Transverse → ToroidalTrace) (w : Transverse) (D S : ToroidalTrace)
    (hD : WeakToroidalDerivative D ((meridionalRadius w)^2 • A 0 w))
    (hS : S = (meridionalRadius w)⁻¹ • A 2 w - ((meridionalRadius w)^2)⁻¹ • D) :
    let r := meridionalRadius w
    let a := fourierCoefficientCLM m D
    let g := fourierCoefficientCLM m S
    ((m : ℂ)*Complex.I) * a = (r : ℂ)^2 * traceMode m (A 0) w ∧
      g = traceMode m (A 2) w / (r : ℂ) - a / (r : ℂ)^2 := by
  let r := meridionalRadius w
  let L := (fourierCoefficientCLM m : ToroidalTrace →L[ℂ] ℂ).restrictScalars ℝ
  have h := fourierCoeff_weakToroidalDerivative hD m
  rw [angularMultiplier] at h
  change L (r^2 • A 0 w) = ((m : ℂ)*Complex.I) * L D at h
  rw [map_smul, Complex.real_smul, Complex.ofReal_pow] at h
  refine ⟨h.symm, ?_⟩
  have he := congrArg L hS
  change L S = L (r⁻¹ • A 2 w - (r^2)⁻¹ • D) at he
  rw [map_sub, map_smul, map_smul] at he
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← div_eq_inv_mul] at he
  exact he

/-- A first variation at a fixed magnetic toroidal label agrees with the
one at a fixed geometric angle when the reference quantity is locally
independent of the toroidal angle. -/
theorem angularRelabeling_firstVariation {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V}
    {t τ : ℝ} {φ : ℝ → ℝ}
    (hF : DifferentiableAt ℝ f (0,t)) (hφ : HasDerivAt φ τ 0) (hφ0 : φ 0 = t)
    (hBase : (fun s => f (0,s)) =ᶠ[𝓝 t] fun _ => f (0,t)) :
    HasDerivAt (fun δ => f (δ,φ δ)) (familyVariation f t) 0 := by
  have hsp : HasDerivAt (fun s : ℝ => ((0 : ℝ),s)) ((0 : ℝ),(1 : ℝ)) t := by
    simpa using (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
  have hDbase := hF.hasFDerivAt.comp_hasDerivAt t hsp
  have hzero : fderiv ℝ f (0,t) (0,1) = 0 := by
    calc
      fderiv ℝ f (0,t) (0,1) = deriv (fun s => f (0,s)) t := hDbase.deriv.symm
      _ = 0 := hBase.deriv_eq.trans (by simp)
  have hpair : HasDerivAt (fun δ : ℝ => (δ,φ δ)) ((1 : ℝ),τ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).prodMk hφ
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpair (by rw [hφ0])
  have he : fderiv ℝ f (0,t) (1,τ) = familyVariation f t := by
    rw [show ((1 : ℝ),τ) = ((1 : ℝ),(0 : ℝ)) + τ • ((0 : ℝ),(1 : ℝ)) by simp,
      map_add, map_smul, hzero, smul_zero, add_zero]
    rfl
  exact h.congr_deriv he

/-- Coordinate data of a tracked line based at a circular reference line.
The two traces are the actual radial displacement and measured strength variation. -/
structure CylindricalLabelPathsAt (B : ℝ × Vec3 ℝ → Vec3 ℝ) (w : Transverse)
    (R Z : ℝ × ℝ → ℝ) (D S : ToroidalTrace) : Prop where
  positiveRadius : 0 < meridionalRadius w
  radialRegular : ∀ t, ContDiffAt ℝ 2 R (0,t)
  verticalRegular : ∀ t, ContDiffAt ℝ 2 Z (0,t)
  radialReference : ∀ t, R (0,t) = meridionalRadius w
  verticalReference : ∀ t, Z (0,t) = w 1
  referenceField : ∀ t, ∀ᶠ δ in 𝓝 0, B (0,circularLinePosition R Z δ t) =
    (R (δ,t))⁻¹ • circleTangent t
  tangentField : ∀ t, ∀ᶠ δ in 𝓝 0, ∃ χ : ℝ, deriv (circularLinePosition R Z δ) t =
    χ • B (δ,circularLinePosition R Z δ t)
  radialTrace : ∀ t : ℝ, D (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation R t)
  strengthTrace : ∀ t : ℝ, S (t : AddCircle (2*Real.pi)) =
    Complex.ofReal (deriv (fun δ => measuredLineStrength B R Z δ t) 0)

set_option maxHeartbeats 550000 in
/-- The vacuum bound for an actual family with tracked magnetic line
paths, the cylindrical trace regularity, and the measured strength.
The radial transport and advection terms are now derived from the same
tracked paths rather than supplied as modal hypotheses. -/
theorem vacuum_bounds_of_fixedLabel_family (m : ℤ) (hm : 2 ≤ m.natAbs)
    (B : ℝ × Vec3 ℝ → Vec3 ℝ) (A : Fin 3 → Transverse → ToroidalTrace)
    (R Z : Transverse → ℝ × ℝ → ℝ) (D S : Transverse → ToroidalTrace)
    (G : ToroidalTrace)
    (hB : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      ContDiffAt ℝ 2 B (0,p) ∧
        ∀ᶠ δ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧ divergence (fun q => B (δ,q)) p = 0)
    (hA4 : ContDiffAt ℝ 4 (A 2) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ w : Transverse in 𝓝 0, ∀ (j : Fin 3) (t : ℝ),
      A j w (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) j (transverseSlice t w) : ℂ))
    (hLines : ∀ᶠ w : Transverse in 𝓝 0, CylindricalLabelPathsAt B w (R w) (Z w) (D w) (S w))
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
  have hDiff (w : Transverse) (hLine : CylindricalLabelPathsAt B w (R w) (Z w) (D w) (S w))
      (h : ∀ t : ℝ, ContDiffAt ℝ 2 B (0,centeredCylindricalChart (transverseSlice t w))) (t : ℝ) :
      DifferentiableAt ℝ B (0,circularLinePosition (R w) (Z w) 0 t) := by
    rw [linePosition_circleReference w t (R w) (Z w) (hLine.radialReference t) (hLine.verticalReference t)]
    exact (h t).differentiableAt (by norm_num)
  have hMode : ∀ᶠ w in 𝓝 0,
      ((m : ℂ)*Complex.I) * a w = (meridionalRadius w : ℂ)^2 * traceMode m (A 0) w ∧
      g w = traceMode m (A 2) w / (meridionalRadius w : ℂ) - a w / (meridionalRadius w : ℂ)^2 := by
    filter_upwards [hB,hLift,hLines] with w hb hl hLine
    have hproof := angular_transport_and_strength_of_line_tangency B A w (R w) (Z w) (D w) (S w)
      hLine.positiveRadius hLine.radialRegular hLine.verticalRegular hLine.radialReference
      hLine.verticalReference (hDiff w hLine (fun t => (hb t).1)) hLine.referenceField hLine.tangentField
      hl hLine.radialTrace hLine.strengthTrace
    exact modal_transport_and_strength_of_angular m A w (D w) (S w) hproof.1 hproof.2
  have hLine0 := hLines.self_of_nhds
  have hr0 (t : ℝ) : R 0 (0,t) = 1 := by rw [hLine0.radialReference t]; simp [meridionalRadius]
  have hz0 (t : ℝ) : Z 0 (0,t) = 0 := hLine0.verticalReference t
  have hAxis := weak_axisDisplacement_of_tangency A (D 0) G hLine0.radialRegular hLine0.verticalRegular
    hr0 hz0 (hDiff 0 hLine0 (fun t => (hB.self_of_nhds t).1)) hLine0.referenceField hLine0.tangentField
    hLift.self_of_nhds hLine0.radialTrace hG
  exact vacuum_bounds_of_periodic_family m hm B A (D 0) G hB hA4 hA hLift hAxis.1 hAxis.2
    (hMode.mono (fun _ h => h.1)) (hMode.mono (fun _ h => h.2)) h0 h1 h2

end
end GarrenBoozer.Vacuum
