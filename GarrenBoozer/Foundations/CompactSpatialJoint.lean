import GarrenBoozer.Foundations.CompactSpatialFamily
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Filter Topology Set

namespace GarrenBoozer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Continuous compact spatial traces evaluate jointly continuously near
every interior point of the spatial compact set. -/
theorem continuousAt_of_compactSpatialTrace {G : Type*} [TopologicalSpace G]
    {K : Set E} [CompactSpace K] {f : ℝ → E → G} {trace : ℝ → C(K,G)} {δ : ℝ} {x₀ : E}
    (hK : K ∈ 𝓝 x₀) (hTrace : ∀ᶠ t in 𝓝 δ, ∀ x : K, trace t x = f t x)
    (hCont : ContinuousAt trace δ) : ContinuousAt (fun p : ℝ × E => f p.1 p.2) (δ,x₀) := by
  classical
  let xstar : K := ⟨x₀,mem_of_mem_nhds hK⟩
  let lift (p : ℝ × E) : K := if hp : p.2 ∈ K then ⟨p.2,hp⟩ else xstar
  have hMem : ∀ᶠ p : ℝ × E in 𝓝 (δ,x₀), p.2 ∈ K := continuous_snd.continuousAt.tendsto.eventually hK
  have hEq : (fun p : ℝ × E => (lift p : E)) =ᶠ[𝓝 (δ,x₀)] Prod.snd :=
    hMem.mono (fun _ hp => by simp [lift,hp])
  have hT : Tendsto lift (𝓝 (δ,x₀)) (𝓝 xstar) :=
    tendsto_subtype_rng.2 (continuous_snd.continuousAt.tendsto.congr' hEq.symm)
  have hLzero : lift (δ,x₀) = xstar := by simp [lift,mem_of_mem_nhds hK,xstar]
  have hLift : ContinuousAt lift (δ,x₀) := by
    unfold ContinuousAt
    rwa [hLzero]
  have hE : ContinuousAt (fun p : ℝ × E => trace p.1 (lift p)) (δ,x₀) :=
    continuous_eval.continuousAt.comp ((hCont.comp continuousAt_fst).prodMk hLift)
  apply hE.congr_of_eventuallyEq
  filter_upwards [hMem,continuous_fst.continuousAt.tendsto.eventually hTrace] with p hp ht
  simp only [lift,hp,dite_true]
  exact (ht ⟨p.2,hp⟩).symm

omit [NormedSpace ℝ E] in
/-- Differentiability of a compact trace gives the actual pointwise
parameter derivative at every point of its spatial domain. -/
theorem hasDerivAt_eval_of_compactSpatialTrace {K : Set E} [CompactSpace K]
    {f : ℝ → E → F} {trace : ℝ → C(K,F)} {G : C(K,F)} {δ : ℝ} {x : K}
    (hTrace : ∀ᶠ t in 𝓝 δ, ∀ x : K, trace t x = f t x)
    (hD : HasDerivAt trace G δ) : HasDerivAt (fun t => f t x) (G x) δ := by
  apply hasDerivAt_iff_tendsto_slope.2
  have hL : Tendsto (fun t => (slope trace δ t) x) (𝓝[≠] δ) (𝓝 (G x)) :=
    (ContinuousMap.evalCLM ℝ x).continuous.continuousAt.tendsto.comp hD.tendsto_slope
  apply hL.congr'
  filter_upwards [hTrace.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [slope_def_module,ContinuousMap.smul_apply,ContinuousMap.sub_apply,ht x,hTrace.self_of_nhds x]

/-- A local representation of finite spatial derivatives in the uniform
norm. The indicated parameter regularities follow by projection from a
real `C²` family in the spatial `C²` norm. -/
structure CompactSpatialC2On (K : Set E) [CompactSpace K] (s : Set ℝ) (f : ℝ → E → F) where
  values : ℝ → C(K,F)
  derivatives : ℝ → C(K,E →L[ℝ] F)
  secondDerivatives : ℝ → C(K,E →L[ℝ] E →L[ℝ] F)
  valuesRegular : ContDiffOn ℝ 2 values s
  derivativesRegular : ContDiffOn ℝ 1 derivatives s
  secondDerivativesContinuous : ContinuousOn secondDerivatives s
  valuesActual : ∀ t ∈ s, ∀ x : K, values t x = f t x
  derivativesActual : ∀ t ∈ s, ∀ x : K, derivatives t x = fderiv ℝ (f t) x
  secondDerivativesActual : ∀ t ∈ s, ∀ x : K, secondDerivatives t x = fderiv ℝ (fderiv ℝ (f t)) x
  spatialRegular : ∀ t ∈ s, ∀ x ∈ K, ContDiffAt ℝ 2 (f t) x

set_option maxHeartbeats 500000 in
/-- Uniform finite spatial norms provide joint `C²` of the actual
parameter-space family on the interior of the compact spatial domain. -/
theorem CompactSpatialC2On.contDiffAt_joint {K : Set E} [CompactSpace K] {s : Set ℝ}
    {f : ℝ → E → F} (h : CompactSpatialC2On K s f) (hs : IsOpen s)
    {δ : ℝ} (hδ : δ ∈ s) {x₀ : E} (hK : K ∈ 𝓝 x₀) :
    ContDiffAt ℝ 2 (fun p : ℝ × E => f p.1 p.2) (δ,x₀) := by
  let : NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let d := s ×ˢ interior K
  let P := fun p : ℝ × E => deriv (fun t => f t p.2) p.1
  let A := fun p : ℝ × E => fderiv ℝ (f p.1) p.2
  let PP := fun p : ℝ × E => deriv (fun t => P (t,p.2)) p.1
  let M := fun p : ℝ × E => deriv (fun t => A (t,p.2)) p.1
  let N := fun p : ℝ × E => fderiv ℝ (A ∘ fun x => (p.1,x)) p.2
  have hD : IsOpen d := hs.prod isOpen_interior
  have hNear (p : ℝ × E) (hp : p ∈ d) : ∀ᶠ q in 𝓝 p, q ∈ d := hD.mem_nhds hp
  have hVals (t : ℝ) (ht : t ∈ s) : ∀ᶠ u in 𝓝 t, ∀ x : K, h.values u x = f u x :=
    (show ∀ᶠ u in 𝓝 t, u ∈ s from hs.mem_nhds ht).mono h.valuesActual
  have hDerivs (t : ℝ) (ht : t ∈ s) : ∀ᶠ u in 𝓝 t, ∀ x : K, h.derivatives u x = A (u,x) :=
    (show ∀ᶠ u in 𝓝 t, u ∈ s from hs.mem_nhds ht).mono h.derivativesActual
  have hV' : ContDiffOn ℝ 1 (deriv h.values) s :=
    h.valuesRegular.deriv_of_isOpen hs (by norm_num)
  have hV'' : ContDiffOn ℝ 0 (deriv (deriv h.values)) s :=
    hV'.deriv_of_isOpen hs (by norm_num)
  have hD' : ContDiffOn ℝ 0 (deriv h.derivatives) s :=
    h.derivativesRegular.deriv_of_isOpen hs (by norm_num)
  have hVd (t : ℝ) (ht : t ∈ s) : HasDerivAt h.values (deriv h.values t) t :=
    ((h.valuesRegular.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hDd (t : ℝ) (ht : t ∈ s) : HasDerivAt h.derivatives (deriv h.derivatives t) t :=
    ((h.derivativesRegular.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hParam (t : ℝ) (ht : t ∈ s) (x : K) : HasDerivAt (fun u => f u x) (deriv h.values t x) t :=
    hasDerivAt_eval_of_compactSpatialTrace (hVals t ht) (hVd t ht)
  have hParamDeriv (t : ℝ) (ht : t ∈ s) (x : K) :
      HasDerivAt (fun u => A (u,x)) (deriv h.derivatives t x) t :=
    hasDerivAt_eval_of_compactSpatialTrace (f := fun u z => A (u,z)) (x := x) (hDerivs t ht) (hDd t ht)
  have hPActual (t : ℝ) (ht : t ∈ s) (x : K) : deriv h.values t x = P (t,x) := (hParam t ht x).deriv.symm
  have hMActual (t : ℝ) (ht : t ∈ s) (x : K) : deriv h.derivatives t x = M (t,x) :=
    (hParamDeriv t ht x).deriv.symm
  have hSecond (t : ℝ) (ht : t ∈ s) (x : K) :
      HasDerivAt (fun u => P (u,x)) (deriv (deriv h.values) t x) t := by
    apply hasDerivAt_eval_of_compactSpatialTrace (f := fun u z => P (u,z))
      (trace := deriv h.values) (x := x)
      ((show ∀ᶠ u in 𝓝 t, u ∈ s from hs.mem_nhds ht).mono hPActual)
    exact ((hV'.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hPCont (p : ℝ × E) (hp : p ∈ d) : ContinuousAt P p := by
    exact continuousAt_of_compactSpatialTrace (f := fun u z => P (u,z)) (trace := deriv h.values)
      (mem_interior_iff_mem_nhds.1 hp.2)
      ((show ∀ᶠ u in 𝓝 p.1, u ∈ s from hs.mem_nhds hp.1).mono hPActual)
      (hV'.continuousOn.continuousAt (hs.mem_nhds hp.1))
  have hMCont (p : ℝ × E) (hp : p ∈ d) : ContinuousAt M p := by
    exact continuousAt_of_compactSpatialTrace (f := fun u z => M (u,z)) (trace := deriv h.derivatives)
      (mem_interior_iff_mem_nhds.1 hp.2)
      ((show ∀ᶠ u in 𝓝 p.1, u ∈ s from hs.mem_nhds hp.1).mono hMActual)
      (hD'.continuousOn.continuousAt (hs.mem_nhds hp.1))
  have hPPCont (p : ℝ × E) (hp : p ∈ d) : ContinuousAt PP p := by
    exact continuousAt_of_compactSpatialTrace (f := fun u z => PP (u,z)) (trace := deriv (deriv h.values))
      (mem_interior_iff_mem_nhds.1 hp.2)
      ((show ∀ᶠ u in 𝓝 p.1, u ∈ s from hs.mem_nhds hp.1).mono
        (fun t ht x => (hSecond t ht x).deriv.symm))
      (hV''.continuousOn.continuousAt (hs.mem_nhds hp.1))
  have hNCont (p : ℝ × E) (hp : p ∈ d) : ContinuousAt N p := by
    exact continuousAt_of_compactSpatialTrace (f := fun u z => N (u,z)) (trace := h.secondDerivatives)
      (mem_interior_iff_mem_nhds.1 hp.2)
      ((show ∀ᶠ u in 𝓝 p.1, u ∈ s from hs.mem_nhds hp.1).mono h.secondDerivativesActual)
      (h.secondDerivativesContinuous.continuousAt (hs.mem_nhds hp.1))
  have hPSpatial (p : ℝ × E) (hp : p ∈ d) : HasFDerivAt (fun x => P (p.1,x)) (M p) p.2 := by
    apply hasFDerivAt_parameterVariation_of_compactTraces (f := f) (spatial := fun u z => A (u,z))
      (g := fun z => P (p.1,z)) (gspatial := fun z => M (p.1,z)) (mem_interior_iff_mem_nhds.1 hp.2)
      (hVd p.1 hp.1) (hDd p.1 hp.1) (hVals p.1 hp.1) (hDerivs p.1 hp.1)
      (hPActual p.1 hp.1) (hMActual p.1 hp.1)
    exact (show ∀ᶠ t in 𝓝 p.1, t ∈ s from hs.mem_nhds hp.1).mono (fun t ht x hx =>
      ((h.spatialRegular t ht x hx).differentiableAt (by norm_num)).hasFDerivAt)
  have hASpatial (p : ℝ × E) (hp : p ∈ d) : HasFDerivAt (fun x => A (p.1,x)) (N p) p.2 :=
    (((h.spatialRegular p.1 hp.1 p.2 (interior_subset hp.2)).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)).hasFDerivAt
  let a : ℝ × E := (δ,x₀)
  have ha : a ∈ d := ⟨hδ,mem_interior_iff_mem_nhds.2 hK⟩
  have hP1 : ContDiffAt ℝ 1 P a := contDiffAt_one_of_parameter_spatial_derivatives
    ((hNear a ha).mono (fun p hp => (hSecond p.1 hp.1 ⟨p.2,interior_subset hp.2⟩).congr_deriv
      (hSecond p.1 hp.1 ⟨p.2,interior_subset hp.2⟩).deriv.symm))
    ((hNear a ha).mono hPSpatial) ((hNear a ha).mono hPPCont) ((hNear a ha).mono hMCont)
  have hA1 : ContDiffAt ℝ 1 A a := contDiffAt_one_of_parameter_spatial_derivatives
    ((hNear a ha).mono (fun p hp => (hParamDeriv p.1 hp.1 ⟨p.2,interior_subset hp.2⟩).congr_deriv
      (hMActual p.1 hp.1 ⟨p.2,interior_subset hp.2⟩)))
    ((hNear a ha).mono hASpatial) ((hNear a ha).mono hMCont) ((hNear a ha).mono hNCont)
  exact contDiffAt_succ_of_parameter_spatial_derivatives 1
    ((hNear a ha).mono (fun p hp => (hParam p.1 hp.1 ⟨p.2,interior_subset hp.2⟩).congr_deriv
      (hPActual p.1 hp.1 ⟨p.2,interior_subset hp.2⟩)))
    ((hNear a ha).mono (fun p hp => ((h.spatialRegular p.1 hp.1 p.2
      (interior_subset hp.2)).differentiableAt (by norm_num)).hasFDerivAt)) hP1 hA1 ((hNear a ha).mono hPCont)

end GarrenBoozer
