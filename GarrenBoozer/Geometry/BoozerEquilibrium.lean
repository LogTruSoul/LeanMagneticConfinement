import GarrenBoozer.Geometry.BoozerResiduals

/-! Exact local equilibrium and coordinate representations at a point of
the punctured Boozer disk. -/

namespace GarrenBoozer.Geometry

open Matrix Filter
open scoped Topology

/-- The physical and coordinate hypotheses used at an off-axis point.
The local angle is a branch on a neighborhood of the point. The magnetic
field and pressure are functions of physical position. -/
structure BoozerEquilibriumAt
    (B chart : Vec3 ℝ → Vec3 ℝ) (p b β χ r : Vec3 ℝ → ℝ)
    (ι I G P : ℝ → ℝ) (a : Vec3 ℝ) (B₀ N : ℝ) : Prop where
  axisStrength : B₀ ≠ 0
  offAxis : a 0 ^ 2 + a 1 ^ 2 ≠ 0
  equilibrium : MagnetohydrostaticAt B p (chart a)
  fieldDifferentiable : DifferentiableAt ℝ B (chart a)
  pressureDifferentiable : DifferentiableAt ℝ p (chart a)
  chartSmooth : ContDiffAt ℝ 2 chart a
  angleSmooth : ContDiffAt ℝ 2 χ a
  betaDifferentiable : DifferentiableAt ℝ β a
  polarCoordinates : ∀ᶠ z in 𝓝 a, z 0 = r z * Real.cos (χ z) ∧ z 1 = r z * Real.sin (χ z)
  currentDifferentiable : DifferentiableAt ℝ I (diskPsi B₀ a)
  toroidalProfileDifferentiable : DifferentiableAt ℝ G (diskPsi B₀ a)
  fluxPressureDifferentiable : DifferentiableAt ℝ P (diskPsi B₀ a)
  pressureProfile : p ∘ chart =ᶠ[𝓝 a] P ∘ diskPsi B₀
  covariantForm : pullbackDual B chart =ᶠ[𝓝 a]
      boozerOneForm (diskPsi B₀) (localBoozerTheta N χ) (fun z ↦ z 2) β I G
  volumeNonzero : (evaluateDiskCoordinates a B₀ N ι I G β b).T ≠ 0
  contravariantField : let c := evaluateDiskCoordinates a B₀ N ι I G β b
    fderiv ℝ chart a c.direction = c.T • B (chart a)
  fluxForm : ∀ x y : Vec3 ℝ,
    (fderiv ℝ chart a x ⨯₃ fderiv ℝ chart a y) ⬝ᵥ B (chart a) =
      (evaluateDiskCoordinates a B₀ N ι I G β b).flux x y

theorem BoozerEquilibriumAt.diskCovector {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β χ r : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ} {a : Vec3 ℝ} {B₀ N : ℝ}
    (h : BoozerEquilibriumAt B chart p b β χ r ι I G P a B₀ N) (x : Vec3 ℝ) :
    pullbackDual B chart a x = (evaluateDiskCoordinates a B₀ N ι I G β b).covector x := by
  rw [congrFun h.covariantForm.self_of_nhds x, boozerOneForm, fderiv_diskPsi,
    fderiv_localBoozerTheta a x N (h.angleSmooth.differentiableAt (by norm_num))
      h.offAxis h.polarCoordinates, fderiv_diskPhi]
  rfl

theorem axisCurrent_eq_zero_of_mhd_ray {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ} (B₀ N φ a : ℝ)
    (hB₀ : 0 < B₀) (ha : 0 < a)
    (hB : ContinuousAt B (chart (radialCoordinateTrace φ 0)))
    (hChart : ContDiffAt ℝ 2 chart (radialCoordinateTrace φ 0))
    (hI : ContinuousOn I (Set.Icc 0 a))
    (hRay : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      ∃ χ r, BoozerEquilibriumAt B chart p b β χ r ι I G P (radialCoordinateTrace φ u) B₀ N) :
    I 0 = 0 := by
  have hN : Set.Icc 0 a ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := by
    have hUpper : ∀ᶠ q : ℝ in 𝓝 0, q < a := Iio_mem_nhds ha
    filter_upwards [self_mem_nhdsWithin, hUpper.filter_mono nhdsWithin_le_nhds]
      with q hq ha'
    exact ⟨hq, ha'.le⟩
  have hI₀ : ContinuousWithinAt I (Set.Ici 0) 0 :=
    (hI 0 ⟨le_rfl, ha.le⟩).mono_of_mem_nhdsWithin hN
  apply axisCurrent_eq_zero (b := b) (β := β) (ι := ι) (G := G) B₀ N φ hB₀ hB hChart hI₀
  filter_upwards [hRay] with u hu x
  obtain ⟨χ, r, h⟩ := hu
  exact h.diskCovector x

theorem BoozerEquilibriumAt.residuals {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β χ r : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ} {a : Vec3 ℝ} {B₀ N : ℝ}
    (h : BoozerEquilibriumAt B chart p b β χ r ι I G P a B₀ N) :
    let c := evaluateDiskCoordinates a B₀ N ι I G β b
    let e := chartFrame chart a
    e.jacobian = B₀*c.T ∧
      e.D c ⬝ᵥ e.D c = (c.H/c.b)^2 ∧
      e.D c ⬝ᵥ e.eU = c.T*(B₀*c.beta*c.u-c.I*c.v/c.q) ∧
      e.D c ⬝ᵥ e.eV = c.T*(B₀*c.beta*c.v+c.I*c.u/c.q) ∧
      fderiv ℝ β a c.direction - deriv G (diskPsi B₀ a) - c.iota*deriv I (diskPsi B₀ a) -
        deriv P (diskPsi B₀ a)*c.T = 0 :=
  rawResiduals_of_mhd_offAxis B₀ N h.axisStrength h.offAxis h.equilibrium h.fieldDifferentiable
    h.pressureDifferentiable h.chartSmooth h.angleSmooth h.betaDifferentiable h.polarCoordinates
    h.currentDifferentiable h.toroidalProfileDifferentiable h.fluxPressureDifferentiable
    h.pressureProfile h.covariantForm h.volumeNonzero h.contravariantField h.fluxForm

end GarrenBoozer.Geometry
