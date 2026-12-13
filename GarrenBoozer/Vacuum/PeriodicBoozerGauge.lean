import GarrenBoozer.Vacuum.BoozerGauge
import GarrenBoozer.Geometry.BoozerResiduals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter Topology Set MeasureTheory

namespace GarrenBoozer.Vacuum

open Geometry Matrix

/-- The poloidal current coefficient vanishes on the axis. The proof uses
the regular cylindrical metric near the axis and evaluates the covector on
the shrinking poloidal tangent, so it needs only continuity of `I` there. -/
theorem axisCurrent_zero_of_regularCovector {B chart : Vec3 ℝ → Vec3 ℝ}
    {ι I G : ℝ → ℝ} {β b : Vec3 ℝ → ℝ} {B₀ N t : ℝ}
    (hC : ContDiffAt ℝ 2 chart ![0,0,t]) (hB : ContinuousAt B (chart ![0,0,t]))
    (hI : ContinuousAt I 0)
    (hCov : ∀ᶠ r in 𝓝[≠] (0 : ℝ), let a : Vec3 ℝ := ![r,0,t]
      pullbackDual B chart a basisV = (evaluateDiskCoordinates a B₀ N ι I G β b).covector basisV) :
    I 0 = 0 := by
  let a : ℝ → Vec3 ℝ := fun r => ![r,0,t]
  let c := fun r => evaluateDiskCoordinates (a r) B₀ N ι I G β b
  let f := fun r => r * (B (chart (a r)) ⬝ᵥ fderiv ℝ chart (a r) basisV)
  let g := fun r => I (B₀ * r^2 / 2)
  have hA : Continuous (fun r : ℝ => a r) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hDF : ContinuousAt (fun r => fderiv ℝ chart (a r)) 0 :=
    ContinuousAt.comp (f := a) (x := (0 : ℝ))
      (hC.continuousAt_fderiv (by norm_num)) hA.continuousAt
  have hChartA : ContinuousAt (chart ∘ a) 0 :=
    ContinuousAt.comp (f := a) (x := (0 : ℝ)) hC.continuousAt hA.continuousAt
  have hBF : ContinuousAt (fun r => B (chart (a r))) 0 :=
    ContinuousAt.comp (f := chart ∘ a) (x := (0 : ℝ)) hB hChartA
  have hF : ContinuousAt f 0 := by
    have hV : ContinuousAt (fun r => fderiv ℝ chart (a r) basisV) 0 := hDF.clm_apply continuousAt_const
    have hMul (i : Fin 3) : ContinuousAt (fun r => B (chart (a r)) i * fderiv ℝ chart (a r) basisV i) 0 :=
      (((continuous_apply i).continuousAt).comp hBF).mul (((continuous_apply i).continuousAt).comp hV)
    have hDot : ContinuousAt (fun r => B (chart (a r)) ⬝ᵥ fderiv ℝ chart (a r) basisV) 0 := by
      simp only [dotProduct,Fin.sum_univ_three]
      exact ((hMul 0).add (hMul 1)).add (hMul 2)
    exact continuousAt_id.mul hDot
  have hG : ContinuousAt g 0 := by
    have hP : ContinuousAt (fun r : ℝ => B₀ * r^2 / 2) 0 := by fun_prop
    have hI' : ContinuousAt I ((fun r : ℝ => B₀ * r^2 / 2) 0) := by simpa using hI
    exact ContinuousAt.comp (f := fun r : ℝ => B₀ * r^2 / 2) (x := (0 : ℝ)) hI' hP
  have hEq : f =ᶠ[𝓝[≠] (0 : ℝ)] g := by
    filter_upwards [hCov,self_mem_nhdsWithin] with r hr hne
    have hNZ : r ≠ 0 := hne
    change r * pullbackDual B chart (a r) basisV = g r
    change pullbackDual B chart (a r) basisV = (c r).covector basisV at hr
    rw [hr,DiskCoordinates.covector_v]
    change r * (B₀ * β (a r) * 0 + I (B₀*(r^2+0^2)/2) * r / (r^2+0^2)) = _
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,mul_zero,zero_add,g]
    field_simp [hNZ]
  have hVal : f 0 = g 0 := tendsto_nhds_unique
    ((hF.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq) (hG.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [f,g] using hVal.symm

private theorem eq_at_axis_of_vacuum_fluxDerivative {f : ℝ → ℝ} {L ψ : ℝ}
    (hC : ContinuousOn f (Icc 0 L)) (hD : DifferentiableOn ℝ f (Ioo 0 L))
    (hZero : ∀ a ∈ Ioo 0 L, deriv f a = 0) (hψ : ψ ∈ Icc 0 L) : f ψ = f 0 := by
  rcases hψ.1.eq_or_lt with h0 | hp
  · rw [← h0]
  obtain ⟨a,ha,hSlope⟩ := exists_deriv_eq_slope f hp
    (hC.mono (Icc_subset_Icc_right hψ.2)) (hD.mono (Ioo_subset_Ioo_right hψ.2))
  have hQuotient := hSlope.symm.trans (hZero a (Ioo_subset_Ioo_right hψ.2 ha))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hQuotient).resolve_right (sub_ne_zero.mpr hp.ne'))

/-- The two angular vacuum closure equations imply constant current and
toroidal period profiles on the whole interval, and flux dependence of
the remaining radial covector component in its interior. Only continuity
of the flux profiles is required at the axis. -/
theorem vacuumBoozer_profiles_of_periodic_closure {I G : ℝ → ℝ} {β : ℝ → ℝ → ℝ → ℝ}
    {L Pθ Pφ : ℝ} (hPθ : 0 < Pθ) (hPφ : 0 < Pφ)
    (hI : ContinuousOn I (Icc 0 L)) (hG : ContinuousOn G (Icc 0 L))
    (hID : DifferentiableOn ℝ I (Ioo 0 L)) (hGD : DifferentiableOn ℝ G (Ioo 0 L))
    (hI0 : I 0 = 0)
    (hθPer : ∀ ψ ∈ Ioo 0 L, ∀ φ, Function.Periodic (fun θ => β ψ θ φ) Pθ)
    (hφPer : ∀ ψ ∈ Ioo 0 L, ∀ θ, Function.Periodic (fun φ => β ψ θ φ) Pφ)
    (hθDeriv : ∀ ψ ∈ Ioo 0 L, ∀ θ φ, HasDerivAt (fun α => β ψ α φ) (deriv I ψ) θ)
    (hφDeriv : ∀ ψ ∈ Ioo 0 L, ∀ θ φ, HasDerivAt (fun α => β ψ θ α) (deriv G ψ) φ) :
    (∀ ψ ∈ Icc 0 L, I ψ = 0 ∧ G ψ = G 0) ∧
    ∀ ψ ∈ Ioo 0 L, ∀ θ φ, β ψ θ φ = β ψ 0 0 := by
  have hIz (ψ : ℝ) (h : ψ ∈ Ioo 0 L) : deriv I ψ = 0 :=
    periodic_constant_derivative _ Pθ _ hPθ (hθPer ψ h 0) (fun θ => hθDeriv ψ h θ 0)
  have hGz (ψ : ℝ) (h : ψ ∈ Ioo 0 L) : deriv G ψ = 0 :=
    periodic_constant_derivative _ Pφ _ hPφ (hφPer ψ h 0) (fun φ => hφDeriv ψ h 0 φ)
  refine ⟨fun ψ h => ⟨(eq_at_axis_of_vacuum_fluxDerivative hI hID hIz h).trans hI0,
    eq_at_axis_of_vacuum_fluxDerivative hG hGD hGz h⟩,?_⟩
  intro ψ h θ φ
  have hcθ : β ψ θ φ = β ψ 0 φ :=
    is_const_of_deriv_eq_zero (fun s => (hθDeriv ψ h s φ).differentiableAt)
      (fun s => (hθDeriv ψ h s φ).deriv.trans (hIz ψ h)) θ 0
  have hcφ : β ψ 0 φ = β ψ 0 0 :=
    is_const_of_deriv_eq_zero (fun s => (hφDeriv ψ h 0 s).differentiableAt)
      (fun s => (hφDeriv ψ h 0 s).deriv.trans (hGz ψ h)) φ 0
  exact hcθ.trans hcφ

/-- The radial part of the covariant vacuum form has an explicit flux
primitive. This primitive shifts the toroidal lift without choosing a
single-valued magnetic potential on a torus. -/
theorem hasDerivAt_vacuumFluxGaugePrimitive {β₀ : ℝ → ℝ} {G₀ a ψ : ℝ}
    (hInt : IntervalIntegrable (fun s => β₀ s / G₀) volume a ψ)
    (hMeas : StronglyMeasurableAtFilter (fun s => β₀ s / G₀) (𝓝 ψ))
    (hC : ContinuousAt β₀ ψ) :
    HasDerivAt (fun b => ∫ s in a..b, β₀ s / G₀) (β₀ ψ / G₀) ψ :=
  intervalIntegral.integral_hasDerivAt_right hInt hMeas (hC.div_const G₀)

/-- A degree-one toroidal angular lift with constant slope has unit slope. -/
theorem toroidalPeriod_eq_one_of_degreeOne {angle : ℝ → ℝ} {P G₀ : ℝ}
    (hP : 0 < P) (hPeriod : ∀ t, angle (t+P) = angle t + P)
    (hSlope : ∀ t, HasDerivAt angle G₀ t) : G₀ = 1 := by
  have hPer : Function.Periodic (fun t => angle t - t) P := by
    intro t
    dsimp
    rw [hPeriod]
    ring
  have hDeriv (t : ℝ) : HasDerivAt (fun t => angle t - t) (G₀-1) t :=
    (hSlope t).sub (hasDerivAt_id t)
  exact sub_eq_zero.mp (periodic_constant_derivative _ P _ hP hPer hDeriv)

end GarrenBoozer.Vacuum
