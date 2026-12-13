import GarrenBoozer.Vacuum.PitchChartFamily
import GarrenBoozer.Vacuum.UngaugedProfiles

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

/-- Finite Cartesian chart regularity and the exact vacuum covariant form
in the reference cross-section labels. The original toroidal angle is
allowed to differ by its normalized reference flux shift. -/
structure UngaugedVacuumFormData (B X : ℝ × Vec3 ℝ → Vec3 ℝ)
    (s : Set Transverse) (chartRegion physicalRegion : Set (Vec3 ℝ))
    (G fluxScale : ℝ → ℝ) (beta : ℝ × Transverse → ℝ)
    (shift fluxShape : Transverse → ℝ) (θ : Vec3 ℝ → ℝ) : Prop where
  chartOpen : IsOpen chartRegion
  physicalOpen : IsOpen physicalRegion
  mapsReference : MapsTo (fun a => X (0,a)) chartRegion physicalRegion
  containsSlices : ∀ w ∈ s, ∀ t : ℝ, transverseSlice t w ∈ chartRegion
  referenceCoordinates : EqOn (fun a => X (0,a)) centeredCylindricalChart chartRegion
  referenceRegular : ContDiffOn ℝ 4 (fun a => X (0,a)) chartRegion
  variationRegular : ContDiffOn ℝ 4 (familyVariation X) chartRegion
  referenceFieldRegular : ContDiffOn ℝ 4 (fun x => B (0,x)) physicalRegion
  jointRegular : ∀ a ∈ chartRegion, ContDiffAt ℝ 2 X (0,a)
  shiftRegular : ContDiffOn ℝ 2 shift s
  fluxShapeRegular : ContDiffOn ℝ 2 fluxShape s
  betaRegular : ∀ w ∈ s, ContDiffAt ℝ 2 beta (0,w)
  toroidalPeriodRegular : DifferentiableAt ℝ G 0
  fluxScaleRegular : DifferentiableAt ℝ fluxScale 0
  covariantForm : ∀ w ∈ s, ∀ (t : ℝ) (i : Fin 3),
    let a := transverseSlice t w
    let v : Vec3 ℝ := Pi.single i 1
    (fun δ => B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a v) =ᶠ[𝓝 0]
      fun δ => boozerOneForm (fun p => fluxScale δ * fluxShape (referenceDiskProjection p))
        θ (shiftedToroidalLabel shift) (fun p => beta (δ,referenceDiskProjection p))
        (fun _ => 0) (fun _ => G δ) a v

/-- The genuine Cartesian Boozer chart expressed in geometric angle at a
fixed cross-section label, with real angular lifts over the whole period. -/
structure PeriodicBoozerGeometryAt (B X : ℝ × Vec3 ℝ → Vec3 ℝ)
    (ρ ζ angle : ℝ × (Transverse × ℝ) → ℝ) (label T : ℝ × ℝ → ℝ)
    (pitch : ℝ → ℝ) (pitchVariation : ℝ) (w v : Transverse) (profile : Transverse → ℝ) : Prop where
  positiveRadius : 0 < meridionalRadius w
  radialJoint : ∀ t, ContDiffAt ℝ 2 ρ (0,(w,t))
  verticalJoint : ∀ t, ContDiffAt ℝ 2 ζ (0,(w,t))
  radialReference : ∀ t, ρ (0,(w,t)) = meridionalRadius w
  verticalReference : ∀ t, ζ (0,(w,t)) = w 1
  referenceSection : ∀ t, (fun a => ρ (0,(a,t))) =ᶠ[𝓝 w] profile
  referenceField : ∀ t, ∀ᶠ δ in 𝓝 0,
    B (0,circularLinePosition (fun p => ρ (p.1,(w,p.2))) (fun p => ζ (p.1,(w,p.2))) δ t) =
      (ρ (δ,(w,t)))⁻¹ • circleTangent t
  radialPeriod : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => ρ (δ,(w,t))) (2*Real.pi)
  verticalPeriod : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => ζ (δ,(w,t))) (2*Real.pi)
  pitchDerivative : HasDerivAt pitch pitchVariation 0
  referencePitch : pitch 0 = 0
  scaleRegular : ∀ t, DifferentiableAt ℝ (fun δ => T (δ,t)) 0
  scaleReference : ∀ t, T (0,t) = (meridionalRadius w)^2
  labelRegular : ∀ t, DifferentiableAt ℝ (fun δ => label (δ,t)) 0
  angleRegular : ∀ t, ContDiffAt ℝ 2 angle (0,(w,label (0,t)))
  referenceAngularDerivative : ∀ t,
    fderiv ℝ (fun a => angle (0,a)) (w,label (0,t)) (0,1) = 1
  contravariantChart : ∀ t, ∀ᶠ δ in 𝓝 0,
    let a := (w,label (δ,t))
    angle (δ,a) = t ∧ GeometricContravariantAt
      (B (δ,circularLinePosition (fun p => ρ (p.1,(w,p.2))) (fun p => ζ (p.1,(w,p.2))) δ t))
      (fun p => X (δ,transverseSlice p.2 p.1)) (fun p => ρ (δ,p)) (fun p => ζ (δ,p))
      (fun p => angle (δ,p)) a v (pitch δ) (T (δ,t))

theorem PeriodicBoozerGeometryAt.fixedCoordinates
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {ρ ζ angle : ℝ × (Transverse × ℝ) → ℝ}
    {label T : ℝ × ℝ → ℝ} {pitch : ℝ → ℝ} {pitchVariation : ℝ}
    {w v : Transverse} {profile : Transverse → ℝ}
    (h : PeriodicBoozerGeometryAt B X ρ ζ angle label T pitch pitchVariation w v profile) :
    PeriodicFixedGeometryAt B w (fun p => ρ (p.1,(w,p.2))) (fun p => ζ (p.1,(w,p.2))) := by
  have hAt (t : ℝ) : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (p.1,(w,p.2))) (0,t) := by fun_prop
  refine ⟨h.positiveRadius,fun t => (h.radialJoint t).comp (0,t) (hAt t),
    fun t => (h.verticalJoint t).comp (0,t) (hAt t),h.radialReference,h.verticalReference,
    h.referenceField,h.radialPeriod,h.verticalPeriod,?_⟩
  exact ⟨_,_,pitch,pitchVariation,_,profile,v,
    radialPitchAt_of_geometricContravariant (chart := fun p => X (p.1,transverseSlice p.2.2 p.2.1))
      h.pitchDerivative h.referencePitch h.scaleRegular
      h.scaleReference h.labelRegular h.angleRegular h.radialJoint h.referenceSection
      h.referenceAngularDerivative h.contravariantChart⟩

theorem PeriodicBoozerGeometryAt.axisTangency
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {ρ ζ angle : ℝ × (Transverse × ℝ) → ℝ}
    {label T : ℝ × ℝ → ℝ} {pitch : ℝ → ℝ} {pitchVariation : ℝ} {profile : Transverse → ℝ}
    (h : PeriodicBoozerGeometryAt B X ρ ζ angle label T pitch pitchVariation 0 0 profile) :
    let R := fun p : ℝ × ℝ => ρ (p.1,(0,p.2))
    let Z := fun p : ℝ × ℝ => ζ (p.1,(0,p.2))
    ∀ t, ∀ᶠ δ in 𝓝 0, ∃ χ : ℝ, deriv (circularLinePosition R Z δ) t =
      χ • B (δ,circularLinePosition R Z δ t) := by
  intro R Z t
  let speed := fun δ => fderiv ℝ (fun a => angle (δ,a)) (0,label (δ,t)) (0,1)
  have hReg : DifferentiableAt ℝ speed 0 := differentiableAt_familyDirectionalDerivative_along
    (h.angleRegular t) ((differentiableAt_const _).prodMk (h.labelRegular t)) (differentiableAt_const _)
  have hPos : speed 0 ≠ 0 := by
    change fderiv ℝ (fun a => angle (0,a)) (0,label (0,t)) (0,1) ≠ 0
    rw [h.referenceAngularDerivative]
    norm_num
  filter_upwards [h.contravariantChart t,hReg.continuousAt.eventually_ne hPos] with δ hGeo hδ
  obtain ⟨hAngle,hData⟩ := hGeo
  obtain ⟨χ,hChi⟩ := axisTangency_of_geometricContravariant hData hδ
  refine ⟨χ,?_⟩
  dsimp only at hChi
  rw [hAngle] at hChi
  exact hChi

/-- The strength measured at a fixed geometric angle has the same first
variation as the strength at the corresponding fixed magnetic labels when
the reference strength is toroidally constant. -/
theorem PeriodicBoozerGeometryAt.strengthFirstVariation
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {ρ ζ angle : ℝ × (Transverse × ℝ) → ℝ}
    {label T : ℝ × ℝ → ℝ} {pitch : ℝ → ℝ} {pitchVariation : ℝ}
    {w v : Transverse} {profile : Transverse → ℝ}
    (h : PeriodicBoozerGeometryAt B X ρ ζ angle label T pitch pitchVariation w v profile)
    {f : ℝ × ℝ → ℝ}
    (hMeasured : ∀ δ t, f (δ,t) =
      let b := B (δ,X (δ,transverseSlice t w))
      Real.sqrt (b ⬝ᵥ b))
    (hF : ∀ t, DifferentiableAt ℝ f (0,t))
    (hReference : ∀ s t, f (0,s) = f (0,t)) (t : ℝ) :
    let R := fun p : ℝ × ℝ => ρ (p.1,(w,p.2))
    let Z := fun p : ℝ × ℝ => ζ (p.1,(w,p.2))
    deriv (fun δ => measuredLineStrength B R Z δ t) 0 = familyVariation f (label (0,t)) := by
  intro R Z
  have hEq : (fun δ => measuredLineStrength B R Z δ t) =ᶠ[𝓝 0] fun δ => f (δ,label (δ,t)) := by
    filter_upwards [h.contravariantChart t] with δ hGeom
    obtain ⟨hAngle,hData⟩ := hGeom
    have hP := hData.position.self_of_nhds
    change X (δ,transverseSlice (label (δ,t)) w) =
      ρ (δ,(w,angle (δ,(w,label (δ,t))))) • circleRadial (angle (δ,(w,label (δ,t)))) +
      ζ (δ,(w,angle (δ,(w,label (δ,t))))) • basisPhi at hP
    rw [hAngle] at hP
    rw [hMeasured δ,hP]
    rfl
  have hBase : (fun s => f (0,s)) =ᶠ[𝓝 (label (0,t))] fun _ => f (0,label (0,t)) :=
    Filter.Eventually.of_forall (fun s => hReference s (label (0,t)))
  have hDer := angularRelabeling_firstVariation (hF (label (0,t)))
    (h.labelRegular t).hasDerivAt rfl hBase
  exact (hDer.congr_of_eventuallyEq hEq).deriv

/-- Vacuum rigidity bounds from a periodic Boozer chart with its actual
covariant and contravariant vacuum representations. The reference
cylindrical alignment and the finite family regularity are explicit.
The proof constructs the Fourier traces, eliminates the pitch correction
and derives their modal regularity from the ungauged covector. -/
theorem vacuum_bounds_of_exact_periodicBoozerChart (m : ℤ) (hm : 2 ≤ m.natAbs)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {chartRegion physicalRegion : Set (Vec3 ℝ)}
    {G fluxScale : ℝ → ℝ} {beta : ℝ × Transverse → ℝ} {shift fluxShape : Transverse → ℝ}
    {θ : Vec3 ℝ → ℝ} (hs : IsOpen s) (h0s : 0 ∈ s)
    (hForm : UngaugedVacuumFormData B X s chartRegion physicalRegion G fluxScale beta shift fluxShape θ)
    (ρ ζ : ℝ × (Transverse × ℝ) → ℝ) (generator : Transverse → Transverse) (hAxis : generator 0 = 0)
    (hGeometry : ∀ w ∈ s, ∃ angle label T pitch pitchVariation profile,
      PeriodicBoozerGeometryAt B X ρ ζ angle label T pitch pitchVariation w (generator w) profile)
    (hB : ∀ w ∈ s, ∀ t : ℝ,
      let p := centeredCylindricalChart (transverseSlice t w)
      ContDiffAt ℝ 2 B (0,p) ∧
        ∀ᶠ δ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧ divergence (fun q => B (δ,q)) p = 0) :
    let R := fun (w : Transverse) (p : ℝ × ℝ) => ρ (p.1,(w,p.2))
    let Z := fun (w : Transverse) (p : ℝ × ℝ) => ζ (p.1,(w,p.2))
    let P := complexDiskTaylor (chartStrengthMode m B R Z) 3
    diskCoeff P 0 0 = 0 → diskCoeff P 1 0 = 0 → diskCoeff P 0 1 = 0 →
    let x := (m : ℝ)^2
    let F := geometricAngularMode m (familyVariation (R 0))
    let Gm := geometricAngularMode m (familyVariation (Z 0))
    let g := diskStrengthJet P
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖Gm‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x F Gm ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) := by
  intro R Z P h0 h1 h2
  have hCovector := UngaugedCovectorChartData.of_vacuumForm hs hForm.chartOpen hForm.physicalOpen
    hForm.mapsReference hForm.containsSlices hForm.referenceCoordinates hForm.referenceRegular
    hForm.variationRegular hForm.referenceFieldRegular hForm.jointRegular hForm.shiftRegular
    hForm.fluxShapeRegular hForm.betaRegular hForm.toroidalPeriodRegular hForm.fluxScaleRegular hForm.covariantForm
  have hFixed (w : Transverse) (hw : w ∈ s) : PeriodicFixedGeometryAt B w (R w) (Z w) := by
    obtain ⟨angle,label,T,pitch,pitchVariation,profile,h⟩ := hGeometry w hw
    exact h.fixedCoordinates
  obtain ⟨angle,label,T,pitch,pitchVariation,profile,h⟩ := hGeometry 0 h0s
  rw [hAxis] at h
  exact vacuum_bounds_of_ungaugedChart_family m hm hs h0s hCovector R Z hB hFixed h.axisTangency h0 h1 h2

/-- The physical joint bound forces the non-rigid displacement mode to
vanish when both measured quasi-axisymmetry defects have zero RMS. -/
theorem vacuumRigidity_of_joint_zeroRms {m : ℤ} (hm : 2 ≤ m.natAbs) {F G : ℂ} {g : Jets ℂ}
    (hBound : optimalSq ((m : ℝ)^2) F G ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g))
    (hQuad : rmsSq (quadraticTrace g) = 0) (hCubic : rmsSq (cubicTrace g) = 0) :
    F = 0 ∧ G = 0 := by
  have hxZ : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hm)
  have hx : 4 ≤ (m : ℝ)^2 := by
    norm_num at hxZ
    exact_mod_cast hxZ
  have h := (all_modes_bound ((m : ℝ)^2) hx F G).trans hBound
  rw [hQuad,hCubic,add_zero] at h
  have hF := Complex.normSq_nonneg F
  have hG := Complex.normSq_nonneg G
  exact ⟨Complex.normSq_eq_zero.mp (by linarith),Complex.normSq_eq_zero.mp (by linarith)⟩

end GarrenBoozer.Vacuum
