import GarrenBoozer.Foundations.CompactSpatialFamily

open Filter Topology Set

namespace GarrenBoozer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Postcomposition is bounded on compact traces with the supremum norm. -/
noncomputable def compactTracePostcompose {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) : C(K,F) →L[ℝ] C(K,G) :=
  ({ toFun := fun f => ⟨L ∘ f,L.continuous.comp f.continuous⟩
     map_add' := fun f g => by ext k; exact L.map_add _ _
     map_smul' := fun a f => by ext k; exact L.map_smul _ _ } : C(K,F) →ₗ[ℝ] C(K,G)).mkContinuous ‖L‖ (fun f => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro k
      exact (L.le_opNorm (f k)).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm k) (norm_nonneg _)))

@[simp] theorem compactTracePostcompose_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (f : C(K,F)) (x : K) : compactTracePostcompose L f x = L (f x) := rfl

theorem hasDerivAt_linear_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : ℝ → F} {f' : F} {δ : ℝ} (h : HasDerivAt f f' δ) :
    HasDerivAt (fun t => L (f t)) (L f') δ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hEq : slope (fun t => L (f t)) δ = L ∘ slope f δ := by
    funext t
    rw [slope_def_module,Function.comp_apply,slope_def_module,map_smul,map_sub]
  rw [hEq]
  exact L.continuous.continuousAt.tendsto.comp h.tendsto_slope

set_option maxHeartbeats 600000 in
/-- The first parameter variation of a finite spatial `Cⁿ` family is
itself spatial `Cⁿ` when the actual spatial derivatives up to that order
vary differentiably in their supremum norms on a compact neighborhood.
The proof identifies the derivative tower using uniform difference
quotients, with no infinite Taylor series assumption. -/
theorem parameterVariation_of_compactSpatialDerivatives {K : Set E} [CompactSpace K]
    {f : ℝ → E → F} {δ : ℝ} {x₀ : E} (n : ℕ) (hK : K ∈ 𝓝 x₀)
    (trace : ∀ k : ℕ, ℝ → C(K,E [×k]→L[ℝ] F))
    (variationTrace : ∀ k : ℕ, C(K,E [×k]→L[ℝ] F))
    (hDiff : ∀ k ≤ n, HasDerivAt (trace k) (variationTrace k) δ)
    (hTrace : ∀ k ≤ n, ∀ᶠ t in 𝓝 δ, ∀ x : K, trace k t x = iteratedFDeriv ℝ k (f t) x)
    (hSpatial : ∀ᶠ t in 𝓝 δ, ∀ x ∈ K, ContDiffAt ℝ n (f t) x) :
    ContDiffAt ℝ n (fun x => deriv (fun t => f t x) δ) x₀ ∧
      ∀ (k : ℕ), k ≤ n → ∀ (hx₀ : x₀ ∈ K),
        iteratedFDeriv ℝ k (fun x => deriv (fun t => f t x) δ) x₀ = variationTrace k ⟨x₀,hx₀⟩ := by
  classical
  let p (x : E) (k : ℕ) : E [×k]→L[ℝ] F :=
    if hx : x ∈ K then variationTrace k ⟨x,hx⟩ else 0
  have hP (k : ℕ) (x : K) : p x k = variationTrace k x := dite_eq_left x.2
  have hSeries : HasFTaylorSeriesUpToOn (n : WithTop ℕ∞) (fun x => deriv (fun t => f t x) δ) p (interior K) := by
    constructor
    · intro x hx
      have hxK := interior_subset hx
      let ev : C(K,E [×0]→L[ℝ] F) →L[ℝ] F :=
        (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousMap.evalCLM ℝ (⟨x,hxK⟩ : K))
      have hd : HasDerivAt (trace 0) (variationTrace 0) δ := hDiff 0 (Nat.zero_le n)
      have hD : HasDerivAt (fun t => ev (trace 0 t)) (ev (variationTrace 0)) δ :=
        hasDerivAt_linear_comp (F := C(K,E [×0]→L[ℝ] F)) (G := F) (f := trace 0)
          (f' := variationTrace 0) (δ := δ) ev hd
      have hEq : (fun t => f t x) =ᶠ[𝓝 δ] fun t => ev (trace 0 t) := by
        filter_upwards [hTrace 0 (Nat.zero_le n)] with t ht
        change f t x = (trace 0 t ⟨x,hxK⟩).curry0
        rw [ht ⟨x,hxK⟩, iteratedFDeriv_zero_eq_comp]
        rfl
      have hDeriv := (hD.congr_of_eventuallyEq hEq).deriv
      rw [hDeriv]
      exact congrArg ContinuousMultilinearMap.curry0 (hP 0 ⟨x,hxK⟩)
    · intro k hk x hx
      have hxK : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
      have hk' : k < n := by exact_mod_cast hk
      let : NormedAddCommGroup (E →L[ℝ] E [×k]→L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
      let curry : (E [×(k+1)]→L[ℝ] F) →L[ℝ] (E →L[ℝ] E [×k]→L[ℝ] F) :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F).toContinuousLinearEquiv.toContinuousLinearMap
      let L := compactTracePostcompose (K := K) (F := E [×(k+1)]→L[ℝ] F) (G := E →L[ℝ] E [×k]→L[ℝ] F) curry
      have hDT : HasDerivAt (fun t => L (trace (k+1) t)) (L (variationTrace (k+1))) δ :=
        hasDerivAt_linear_comp (F := C(K,E [×(k+1)]→L[ℝ] F)) (G := C(K,E →L[ℝ] E [×k]→L[ℝ] F))
          (f := trace (k+1)) (f' := variationTrace (k+1)) (δ := δ) L (hDiff (k+1) (by omega))
      have hU : ∀ᶠ t in 𝓝 δ, ∀ x : K, L (trace (k+1) t) x = fderiv ℝ (iteratedFDeriv ℝ k (f t)) x := by
        filter_upwards [hTrace (k+1) (by omega)] with t ht x
        rw [fderiv_iteratedFDeriv,Function.comp_apply]
        exact congrArg curry (ht x)
      have hV : ∀ z : K, L (variationTrace (k+1)) z = (p z (k+1)).curryLeft := by
        intro z
        rw [hP]
        rfl
      have hSp : ∀ᶠ t in 𝓝 δ, ∀ y ∈ K,
          HasFDerivAt (iteratedFDeriv ℝ k (f t)) (fderiv ℝ (iteratedFDeriv ℝ k (f t)) y) y := by
        filter_upwards [hSpatial] with t ht y hy
        exact ((ht y hy).differentiableAt_iteratedFDeriv (by exact_mod_cast hk')).hasFDerivAt
      exact (hasFDerivAt_parameterVariation_of_compactTraces
        (g := fun y => p y k) (gspatial := fun y => (p y (k+1)).curryLeft) hxK (hDiff k hk'.le) hDT
        (hTrace k hk'.le) hU (fun z => (hP k z).symm) hV hSp).hasFDerivWithinAt
    · intro k _
      apply ContinuousOn.mono ?_ interior_subset
      apply continuousOn_iff_continuous_domRestrict.2
      exact (variationTrace k).continuous.congr (fun x : K => (hP k x).symm)
  have hx₀ := mem_interior_iff_mem_nhds.mpr hK
  have hReg : ContDiffAt ℝ n (fun x => deriv (fun t => f t x) δ) x₀ :=
    hSeries.contDiffOn.contDiffAt (isOpen_interior.mem_nhds hx₀)
  refine ⟨hReg,fun k hk hx => ?_⟩
  have hIdent := hSeries.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (show (k : WithTop ℕ∞) ≤ n by exact_mod_cast hk) isOpen_interior.uniqueDiffOn hx₀
  rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_interior.uniqueDiffOn
    (hReg.of_le (by exact_mod_cast hk)) hx₀, hP k ⟨x₀,hx⟩] at hIdent
  exact hIdent.symm

theorem contDiffAt_parameterVariation_of_compactSpatialDerivatives {K : Set E} [CompactSpace K]
    {f : ℝ → E → F} {δ : ℝ} {x₀ : E} (n : ℕ) (hK : K ∈ 𝓝 x₀)
    (trace : ∀ k : ℕ, ℝ → C(K,E [×k]→L[ℝ] F))
    (variationTrace : ∀ k : ℕ, C(K,E [×k]→L[ℝ] F))
    (hDiff : ∀ k ≤ n, HasDerivAt (trace k) (variationTrace k) δ)
    (hTrace : ∀ k ≤ n, ∀ᶠ t in 𝓝 δ, ∀ x : K, trace k t x = iteratedFDeriv ℝ k (f t) x)
    (hSpatial : ∀ᶠ t in 𝓝 δ, ∀ x ∈ K, ContDiffAt ℝ n (f t) x) :
    ContDiffAt ℝ n (fun x => deriv (fun t => f t x) δ) x₀ :=
  (parameterVariation_of_compactSpatialDerivatives n hK trace variationTrace hDiff hTrace hSpatial).1

end GarrenBoozer
