import GarrenBoozer.Geometry.DiskDifferentials

/-! Eq. (7) of the manuscript as five pointwise identities away from the axis.
The disk itself remains regular through the axis. Only the use of a local
poloidal angle in the Boozer representations is restricted to the punctured disk. -/

namespace GarrenBoozer.Geometry

open Matrix Filter
open scoped Topology

noncomputable def evaluateDiskCoordinates (a : Vec3 ℝ) (B₀ N : ℝ)
    (ι I G : ℝ → ℝ) (β b : Vec3 ℝ → ℝ) : DiskCoordinates ℝ :=
  let ψ := diskPsi B₀ a
  ⟨a 0, a 1, B₀, ι ψ, N, I ψ, G ψ, β a, b a⟩

/-- The physical MHD force balance and the contravariant, covariant and flux
Boozer representations imply all five residuals without taking any jets. -/
theorem rawResiduals_of_mhd_offAxis {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β χ r : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ} {a : Vec3 ℝ} (B₀ N : ℝ)
    (hB₀ : B₀ ≠ 0) (hq : a 0 ^ 2 + a 1 ^ 2 ≠ 0)
    (hmhd : MagnetohydrostaticAt B p (chart a)) (hB : DifferentiableAt ℝ B (chart a))
    (hp : DifferentiableAt ℝ p (chart a)) (hChart : ContDiffAt ℝ 2 chart a)
    (hχ : ContDiffAt ℝ 2 χ a) (hβ : DifferentiableAt ℝ β a)
    (hpolar : ∀ᶠ z in 𝓝 a, z 0 = r z * Real.cos (χ z) ∧ z 1 = r z * Real.sin (χ z))
    (hI : DifferentiableAt ℝ I (diskPsi B₀ a)) (hG : DifferentiableAt ℝ G (diskPsi B₀ a))
    (hP : DifferentiableAt ℝ P (diskPsi B₀ a))
    (hpressure : p ∘ chart =ᶠ[𝓝 a] P ∘ diskPsi B₀)
    (hcov : pullbackDual B chart =ᶠ[𝓝 a]
      boozerOneForm (diskPsi B₀) (localBoozerTheta N χ) (fun z ↦ z 2) β I G)
    (hT : (evaluateDiskCoordinates a B₀ N ι I G β b).T ≠ 0)
    (hcontra : let c := evaluateDiskCoordinates a B₀ N ι I G β b
      fderiv ℝ chart a c.direction = c.T • B (chart a))
    (hflux : ∀ x y : Vec3 ℝ,
      (fderiv ℝ chart a x ⨯₃ fderiv ℝ chart a y) ⬝ᵥ B (chart a) =
        (evaluateDiskCoordinates a B₀ N ι I G β b).flux x y) :
    let c := evaluateDiskCoordinates a B₀ N ι I G β b
    let e := chartFrame chart a
    e.jacobian = B₀ * c.T ∧
      e.D c ⬝ᵥ e.D c = (c.H / c.b) ^ 2 ∧
      e.D c ⬝ᵥ e.eU = c.T * (B₀ * c.beta * c.u - c.I * c.v / c.q) ∧
      e.D c ⬝ᵥ e.eV = c.T * (B₀ * c.beta * c.v + c.I * c.u / c.q) ∧
      fderiv ℝ β a c.direction - deriv G (diskPsi B₀ a) - c.iota * deriv I (diskPsi B₀ a) -
        deriv P (diskPsi B₀ a) * c.T = 0 := by
  dsimp only
  let c := evaluateDiskCoordinates a B₀ N ι I G β b
  let e := chartFrame chart a
  have hq₀ : c.q ≠ 0 := hq
  have hψ₀ (y : Vec3 ℝ) : fderiv ℝ (diskPsi B₀) a y = c.dpsi y := fderiv_diskPsi B₀ a y
  have hθ₀ (y : Vec3 ℝ) : fderiv ℝ (localBoozerTheta N χ) a y = c.dtheta y :=
    fderiv_localBoozerTheta a y N (hχ.differentiableAt (by norm_num)) hq hpolar
  have hcov₀ (x : Vec3 ℝ) : B (chart a) ⬝ᵥ e.lift x = c.covector x := by
    rw [chartFrame_lift]
    change pullbackDual B chart a x = _
    rw [congrFun hcov.self_of_nhds x, boozerOneForm, hψ₀, hθ₀, fderiv_diskPhi]
    rfl
  have hcontra₀ : e.D c = c.T • B (chart a) := by
    unfold TangentFrame.D
    rw [chartFrame_lift]
    exact hcontra
  have hflux₀ (x y : Vec3 ℝ) : (e.lift x ⨯₃ e.lift y) ⬝ᵥ B (chart a) = c.flux x y := by
    simpa only [e, chartFrame_lift] using hflux x y
  obtain ⟨hJ, hS, hA, hC⟩ := e.algebraicResiduals c hq₀ (B (chart a)) hcontra₀ hcov₀ hflux₀
  have hφ : ContDiffAt ℝ 2 (fun z : Vec3 ℝ ↦ z 2) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.contDiffAt
  exact ⟨hJ, hS, hA, hC, magneticDifferentialEquation_of_mhd hmhd hB hp hChart
    (contDiff_diskPsi B₀).contDiffAt (contDiffAt_localBoozerTheta hχ N) hφ hβ hI hG hP
    hq₀ hB₀ hT hcontra hcov hpressure hψ₀ hθ₀ (fderiv_diskPhi a)⟩

def radialCoordinateTrace (φ u : ℝ) : Vec3 ℝ := ![u, 0, φ]

/-- Regularity of the pulled-back covector gives `I(0) = 0`. Evaluating on the
poloidal generator along `v = 0` produces the factor `u` from `eθ = u eV`.
The current profile need only be continuous from the physical side. -/
theorem axisCurrent_eq_zero {B chart : Vec3 ℝ → Vec3 ℝ} {b β : Vec3 ℝ → ℝ}
    {ι I G : ℝ → ℝ} (B₀ N φ : ℝ) (hB₀ : 0 < B₀)
    (hB : ContinuousAt B (chart (radialCoordinateTrace φ 0)))
    (hChart : ContDiffAt ℝ 2 chart (radialCoordinateTrace φ 0))
    (hI : ContinuousWithinAt I (Set.Ici 0) 0)
    (hcov : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), ∀ y : Vec3 ℝ,
      pullbackDual B chart (radialCoordinateTrace φ u) y =
        (evaluateDiskCoordinates (radialCoordinateTrace φ u) B₀ N ι I G β b).covector y) :
    I 0 = 0 := by
  have htrace : Continuous (radialCoordinateTrace φ) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [radialCoordinateTrace, continuous_const]
    exact continuous_id
  have hChartTrace : ContinuousAt (chart ∘ radialCoordinateTrace φ) 0 :=
    hChart.continuousAt.comp htrace.continuousAt
  have hFieldComp : ContinuousAt (B ∘ (chart ∘ radialCoordinateTrace φ)) 0 :=
    ContinuousAt.comp (f := chart ∘ radialCoordinateTrace φ) (x := (0 : ℝ)) hB hChartTrace
  have hField : ContinuousAt (fun u ↦ B (chart (radialCoordinateTrace φ u))) 0 := hFieldComp
  have hChart' : ContinuousAt (fderiv ℝ chart) (radialCoordinateTrace φ 0) :=
    (hChart.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt
  have hFrame : ContinuousAt (fun u ↦ fderiv ℝ chart (radialCoordinateTrace φ u) basisV) 0 :=
    (hChart'.clm_apply continuousAt_const).comp htrace.continuousAt
  have htest : ContinuousAt (fun u ↦ pullbackDual B chart (radialCoordinateTrace φ u) basisV) 0 := by
    simp only [pullbackDual, dotProduct, Fin.sum_univ_three]
    have hf (i : Fin 3) := (continuous_apply i).continuousAt.comp hField
    have he (i : Fin 3) := (continuous_apply i).continuousAt.comp hFrame
    exact (((hf 0).mul (he 0)).add ((hf 1).mul (he 1))).add ((hf 2).mul (he 2))
  have hlimit : Tendsto (fun u ↦ u * pullbackDual B chart (radialCoordinateTrace φ u) basisV)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun u ↦ u * pullbackDual B chart (radialCoordinateTrace φ u) basisV) 0 :=
      continuousAt_id.mul htest
    simpa only [zero_mul] using (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hψcont : ContinuousAt (fun u : ℝ ↦ B₀ * u ^ 2 / 2) 0 :=
    (continuous_const.mul (continuous_id.pow 2) |>.div_const 2).continuousAt
  have hψ : Tendsto (fun u : ℝ ↦ B₀ * u ^ 2 / 2) (𝓝[>] (0 : ℝ)) (𝓝[Set.Ici 0] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall (fun u ↦ ?_)⟩
    · simpa using (hψcont.continuousWithinAt (s := Set.Ioi 0)).tendsto
    · exact div_nonneg (mul_nonneg hB₀.le (sq_nonneg u)) (by norm_num)
  have hIlim := hI.tendsto.comp hψ
  have hEq : (fun u ↦ I (B₀ * u ^ 2 / 2)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun u ↦ u * pullbackDual B chart (radialCoordinateTrace φ u) basisV) := by
    have hpos : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
    filter_upwards [hcov, hpos] with u hu hpu
    have hh := hu (u • basisV)
    have hv : pullbackDual B chart (radialCoordinateTrace φ u) (u • basisV) =
        u * pullbackDual B chart (radialCoordinateTrace φ u) basisV := by
      simp [pullbackDual, dotProduct_smul, smul_eq_mul]
    rw [← hv, hh]
    simp [evaluateDiskCoordinates, diskPsi, radialCoordinateTrace, DiskCoordinates.covector,
      DiskCoordinates.dtheta, DiskCoordinates.dchi, DiskCoordinates.dpsi, DiskCoordinates.q,
      basisV, pow_two, div_self (mul_ne_zero hpu.ne' hpu.ne')]
  exact tendsto_nhds_unique hIlim (hlimit.congr' hEq.symm)

end GarrenBoozer.Geometry
