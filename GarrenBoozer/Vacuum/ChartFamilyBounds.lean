import GarrenBoozer.Vacuum.FixedPeriodicBounds
import GarrenBoozer.Vacuum.CovectorVariation

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis AddCircle Matrix

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The actual normalized-period Fourier coefficient of a real angular
lift. Its restriction to one period is used to evaluate the integral. -/
noncomputable def geometricAngularMode (m : ℤ) (f : ℝ → ℝ) : ℂ :=
  fourierCoeff (AddCircle.liftIco (2 * Real.pi) 0 (fun t => Complex.ofReal (f t))) m

/-- The first measured field-strength variation at fixed chart labels,
projected onto the normalized geometric angular mode. -/
noncomputable def chartStrengthMode (m : ℤ) (B : ℝ × Vec3 ℝ → Vec3 ℝ)
    (R Z : Transverse → ℝ × ℝ → ℝ) (w : Transverse) : ℂ :=
  geometricAngularMode m (fun t => deriv (fun δ => measuredLineStrength B (R w) (Z w) δ t) 0)

theorem traceMode_eq_geometricAngularMode (m : ℤ) {A : ToroidalTrace} {f : ℝ → ℝ}
    (hA : ∀ t : ℝ, A (t : AddCircle (2*Real.pi)) = Complex.ofReal (f t)) :
    fourierCoefficientCLM m A = geometricAngularMode m f := by
  rw [fourierCoefficientCLM_apply]
  unfold geometricAngularMode
  congr 1
  funext θ
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico θ
  rw [hA t,AddCircle.liftIco_zero_coe_apply ht]

/-- Data from the ungauged Cartesian embedding in the normalized circular
reference labels. Periodic vacuum closure supplies the angle-independent
covariant profiles without imposing higher smoothness on their flux part. -/
structure UngaugedCovectorChartData (B X : ℝ × Vec3 ℝ → Vec3 ℝ)
    (s : Set Transverse) (chartRegion physicalRegion : Set (Vec3 ℝ))
    (profile : Fin 3 → ℝ → Transverse → ℝ) : Prop where
  chartOpen : IsOpen chartRegion
  physicalOpen : IsOpen physicalRegion
  mapsReference : MapsTo (fun a => X (0,a)) chartRegion physicalRegion
  containsSlices : ∀ w ∈ s, ∀ t : ℝ, transverseSlice t w ∈ chartRegion
  referenceCoordinates : EqOn (fun a => X (0,a)) centeredCylindricalChart chartRegion
  referenceRegular : ContDiffOn ℝ 4 (fun a => X (0,a)) chartRegion
  variationRegular : ContDiffOn ℝ 4 (familyVariation X) chartRegion
  referenceFieldRegular : ContDiffOn ℝ 4 (fun x => B (0,x)) physicalRegion
  jointRegular : ∀ a ∈ chartRegion, ContDiffAt ℝ 2 X (0,a)
  covectorRow : ∀ w ∈ s, ∀ (t : ℝ) (i : Fin 3),
    let a := transverseSlice t w
    (fun δ => B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a (Pi.single i 1)) =ᶠ[𝓝 0]
      fun δ => profile i δ w
  profileVariationRegular : ∀ i, DifferentiableOn ℝ (fun w => deriv (fun δ => profile i δ w) 0) s

/-- The geometric data of periodic fixed-coordinate meridional paths,
before the angular trace maps are constructed. -/
structure PeriodicFixedGeometryAt (B : ℝ × Vec3 ℝ → Vec3 ℝ) (w : Transverse)
    (R Z : ℝ × ℝ → ℝ) : Prop where
  positiveRadius : 0 < meridionalRadius w
  radialRegular : ∀ t, ContDiffAt ℝ 2 R (0,t)
  verticalRegular : ∀ t, ContDiffAt ℝ 2 Z (0,t)
  radialReference : ∀ t, R (0,t) = meridionalRadius w
  verticalReference : ∀ t, Z (0,t) = w 1
  referenceField : ∀ t, ∀ᶠ δ in 𝓝 0, B (0,circularLinePosition R Z δ t) =
    (R (δ,t))⁻¹ • circleTangent t
  radialPeriod : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => R (δ,t)) (2*Real.pi)
  verticalPeriod : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => Z (δ,t)) (2*Real.pi)
  radialPitch : ∃ scale poloidal pitch pitchVariation referenceSection profile v,
    RadialPitchAt B w R Z scale poloidal pitch pitchVariation referenceSection profile v

/-- The vacuum inequalities for the geometric angular coefficients of the
actual chart displacements and measured field strength. The finite
regularity and angle-independent ungauged covector row furnish all trace maps
and all required modal regularity. The projected pitch equation and the
reference chart normalization remain geometric hypotheses. -/
theorem vacuum_bounds_of_ungaugedChart_family (m : ℤ) (hm : 2 ≤ m.natAbs)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {chartRegion physicalRegion : Set (Vec3 ℝ)}
    {profile : Fin 3 → ℝ → Transverse → ℝ} (hs : IsOpen s) (h0s : 0 ∈ s)
    (hChart : UngaugedCovectorChartData B X s chartRegion physicalRegion profile)
    (R Z : Transverse → ℝ × ℝ → ℝ)
    (hB : ∀ w ∈ s, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      ContDiffAt ℝ 2 B (0,p) ∧
        ∀ᶠ δ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧ divergence (fun q => B (δ,q)) p = 0)
    (hGeometry : ∀ w ∈ s, PeriodicFixedGeometryAt B w (R w) (Z w))
    (hAxisTangency : ∀ t, ∀ᶠ δ in 𝓝 0, ∃ χ : ℝ, deriv (circularLinePosition (R 0) (Z 0) δ) t =
      χ • B (δ,circularLinePosition (R 0) (Z 0) δ t))
    (h0 : diskCoeff (complexDiskTaylor (chartStrengthMode m B R Z) 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor (chartStrengthMode m B R Z) 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor (chartStrengthMode m B R Z) 3) 0 1 = 0) :
    let x := (m : ℝ)^2
    let F := geometricAngularMode m (familyVariation (R 0))
    let G := geometricAngularMode m (familyVariation (Z 0))
    let g := diskStrengthJet (complexDiskTaylor (chartStrengthMode m B R Z) 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖G‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x F G ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) := by
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm
  have hNear : ∀ᶠ w in 𝓝 0, w ∈ s := hs.mem_nhds h0s
  have hAExist (w : s) : ∃ A : Fin 3 → ToroidalTrace, ∀ (i : Fin 3) (t : ℝ),
      A i (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) i (transverseSlice t w) : ℂ) :=
    periodicCovectorTraces_of_eulerianFamily (fun t => (hB w w.2 t).1)
  classical
  choose covector hCovector using hAExist
  let A : Fin 3 → Transverse → ToroidalTrace := fun i w => if hw : w ∈ s then covector ⟨w,hw⟩ i else 0
  have hLift (w : Transverse) (hw : w ∈ s) (i : Fin 3) (t : ℝ) :
      A i w (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) i (transverseSlice t w) : ℂ) := by
    simpa only [A,dite_eq_left hw] using hCovector ⟨w,hw⟩ i t
  have hBD (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      DifferentiableAt ℝ B (0,X (0,transverseSlice t w)) := by
    have hRef : X (0,transverseSlice t w) = centeredCylindricalChart (transverseSlice t w) :=
      hChart.referenceCoordinates (hChart.containsSlices w hw t)
    rw [hRef]
    exact (hB w hw t).1.differentiableAt (by norm_num)
  have hAReg (i : Fin 3) : DifferentiableOn ℝ (A i) s := by
    obtain ⟨C,hC,hSplit⟩ := covectorTrace_split_of_ungaugedCovector A hs hChart.chartOpen
      hChart.physicalOpen hChart.mapsReference hChart.containsSlices hChart.referenceCoordinates
      hChart.referenceRegular hChart.variationRegular hChart.referenceFieldRegular hChart.jointRegular
      hBD profile hChart.covectorRow hLift i
    exact differentiableOn_covectorTrace_of_split (hChart.profileVariationRegular i) hC hSplit
  have hMerid (i : Fin 2) : ContDiffAt ℝ 3 (traceMode m (A i.castSucc)) 0 :=
    traceMode_regular_of_ungaugedCovector m hm0 A hs h0s hChart.chartOpen hChart.physicalOpen
      hChart.mapsReference hChart.containsSlices hChart.referenceCoordinates hChart.referenceRegular
      hChart.variationRegular hChart.referenceFieldRegular hChart.jointRegular hBD
      profile hChart.covectorRow hLift i.castSucc
  have hLabelEx (w : s) : ∃ D G S : ToroidalTrace,
      CylindricalFixedCoordinatesAt B w (R w) (Z w) D S ∧
      ∀ t : ℝ, G (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation (Z w) t) := by
    have hg := hGeometry w w.2
    have hBreg (t : ℝ) : ContDiffAt ℝ 2 B (0,circularLinePosition (R w) (Z w) 0 t) := by
      rw [linePosition_circleReference w t (R w) (Z w) (hg.radialReference t) (hg.verticalReference t)]
      exact (hB w w.2 t).1
    obtain ⟨D,G,S,hD,hG,hS⟩ := periodicLabelTraces_of_toroidal_reference hBreg
      hg.radialRegular hg.verticalRegular (fun t => by rw [hg.radialReference]; exact hg.positiveRadius.ne')
      (fun t => (hg.referenceField t).self_of_nhds) hg.radialPeriod hg.verticalPeriod
    exact ⟨D,G,S,⟨hg.positiveRadius,hg.radialRegular,hg.verticalRegular,hg.radialReference,
      hg.verticalReference,hg.referenceField,hg.radialPitch,hD,hS⟩,hG⟩
  choose radial vertical strength hTraces hVertical using hLabelEx
  let D : Transverse → ToroidalTrace := fun w => if hw : w ∈ s then radial ⟨w,hw⟩ else 0
  let S : Transverse → ToroidalTrace := fun w => if hw : w ∈ s then strength ⟨w,hw⟩ else 0
  let G := vertical ⟨0,h0s⟩
  have hPaths (w : Transverse) (hw : w ∈ s) :
      CylindricalFixedCoordinatesAt B w (R w) (Z w) (D w) (S w) := by
    simpa only [D,S,dite_eq_left hw] using hTraces ⟨w,hw⟩
  have hAxisF := traceMode_eq_geometricAngularMode m (hPaths 0 h0s).radialTrace
  have hAxisG : fourierCoefficientCLM m G = geometricAngularMode m (familyVariation (Z 0)) :=
    traceMode_eq_geometricAngularMode m (hVertical ⟨0,h0s⟩)
  have hSEq : (fun w => fourierCoefficientCLM m (S w)) =ᶠ[𝓝 0] chartStrengthMode m B R Z :=
    hNear.mono (fun w hw => traceMode_eq_geometricAngularMode m (hPaths w hw).strengthTrace)
  have hTaylor := complexDiskTaylor_congr hSEq 3
  have h := vacuum_bounds_of_periodic_fixedCoordinate_family_of_meridional_regular m hm B A R Z D S G
    (hNear.mono hB) hMerid
    (hNear.mono (fun w hw i => (hAReg i w hw).differentiableAt (hs.mem_nhds hw)))
    (hNear.mono hLift) (hNear.mono hPaths) hAxisTangency (hVertical ⟨0,h0s⟩)
    ((congrArg (fun P => diskCoeff P 0 0) hTaylor).trans h0)
    ((congrArg (fun P => diskCoeff P 1 0) hTaylor).trans h1)
    ((congrArg (fun P => diskCoeff P 0 1) hTaylor).trans h2)
  dsimp only at h ⊢
  simpa only [hAxisF,hAxisG,hTaylor] using h

end GarrenBoozer.Vacuum
