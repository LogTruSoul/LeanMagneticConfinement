import GarrenBoozer.Foundations.ParameterSpatialDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Compact

open Filter Topology Set

namespace GarrenBoozer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
/-- A derivative of a compact spatial trace in the supremum norm gives
uniform convergence of the actual difference quotients. -/
theorem tendstoUniformlyOn_parameterSlopes {K : Set E} [CompactSpace K]
    {f : ℝ → E → F} {trace : ℝ → C(K,F)} {g : E → F} {G : C(K,F)} {δ : ℝ}
    (hDeriv : HasDerivAt trace G δ)
    (hTrace : ∀ᶠ t in 𝓝 δ, ∀ x : K, trace t x = f t x)
    (hG : ∀ x : K, G x = g x) :
    TendstoUniformlyOn (fun t x => slope (fun t => f t x) δ t) g (𝓝[≠] δ) K := by
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hU : Tendsto (slope trace δ) (𝓝[≠] δ) (𝓝 G) := hDeriv.tendsto_slope
  rw [ContinuousMap.tendsto_iff_tendstoUniformly] at hU
  have hEq : (fun (t : ℝ) (x : K) => slope trace δ t x) =ᶠ[𝓝[≠] δ]
      (fun (t : ℝ) (x : K) => slope (fun t => f t x) δ t) := by
    filter_upwards [hTrace.filter_mono nhdsWithin_le_nhds] with t ht
    funext x
    simp only [slope_def_module,ContinuousMap.smul_apply,ContinuousMap.sub_apply,ht x,hTrace.self_of_nhds x]
  rw [show (g ∘ Subtype.val : K → F) = ⇑G from funext (fun x => (hG x).symm)]
  exact (tendstoUniformly_congr hEq).1 hU

/-- Taking the actual parameter derivative commutes with taking the
spatial derivative on a compact neighborhood. The hypotheses are the
derivatives in the two spatial supremum norms, so this introduces no
unproved interchange of mixed derivatives. -/
theorem hasFDerivAt_parameterVariation_of_compactTraces {K : Set E} [CompactSpace K]
    {f : ℝ → E → F} {spatial : ℝ → E → E →L[ℝ] F}
    {trace : ℝ → C(K,F)} {spatialTrace : ℝ → C(K,E →L[ℝ] F)}
    {g : E → F} {gspatial : E → E →L[ℝ] F}
    {G : C(K,F)} {Gspatial : C(K,E →L[ℝ] F)} {δ : ℝ} {x₀ : E}
    (hK : K ∈ 𝓝 x₀)
    (hDeriv : HasDerivAt trace G δ) (hDSpatial : HasDerivAt spatialTrace Gspatial δ)
    (hTrace : ∀ᶠ t in 𝓝 δ, ∀ x : K, trace t x = f t x)
    (hTraceSpatial : ∀ᶠ t in 𝓝 δ, ∀ x : K, spatialTrace t x = spatial t x)
    (hG : ∀ x : K, G x = g x) (hGSpatial : ∀ x : K, Gspatial x = gspatial x)
    (hSpatial : ∀ᶠ t in 𝓝 δ, ∀ x ∈ K, HasFDerivAt (f t) (spatial t x) x) :
    HasFDerivAt g (gspatial x₀) x₀ := by
  have hU := tendstoUniformlyOn_parameterSlopes hDeriv hTrace hG
  have hUD := tendstoUniformlyOn_parameterSlopes hDSpatial hTraceSpatial hGSpatial
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun t x => slope (fun t => f t x) δ t)
    (hUD.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hK))
  · have hK' : ∀ᶠ x in 𝓝 x₀, x ∈ K := hK
    have hSpatial' : ∀ᶠ t in 𝓝[≠] δ, ∀ x ∈ K, HasFDerivAt (f t) (spatial t x) x :=
      hSpatial.filter_mono nhdsWithin_le_nhds
    have hNear := hSpatial'.prod_mk hK'
    filter_upwards [hNear] with p hp
    have h₀ := hSpatial.self_of_nhds p.2 hp.2
    have ht := hp.1 p.2 hp.2
    simp only [slope_def_module]
    exact (ht.sub h₀).const_smul _
  · have hK' : ∀ᶠ x in 𝓝 x₀, x ∈ K := hK
    exact hK'.mono (fun _ hx => hU.tendsto_at hx)

end GarrenBoozer
