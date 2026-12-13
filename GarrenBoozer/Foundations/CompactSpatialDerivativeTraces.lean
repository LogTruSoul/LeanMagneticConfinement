import GarrenBoozer.Foundations.CompactSpatialJoint
import GarrenBoozer.Foundations.CompactSpatialVariations

open Filter Topology Set

namespace GarrenBoozer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local finite spatial derivative traces with two parameter derivatives
in each spatial supremum norm. This is the derivative-coordinate form of
`C²` dependence in a finite spatial `Cⁿ` norm. -/
structure CompactSpatialDerivativeTraces (K : Set E) [CompactSpace K] (s : Set ℝ)
    (n : ℕ) (f : ℝ → E → F) where
  trace : ∀ k : ℕ, ℝ → C(K,E [×k]→L[ℝ] F)
  parameterRegular : ∀ k ≤ n, ContDiffOn ℝ 2 (trace k) s
  traceActual : ∀ k ≤ n, ∀ t ∈ s, ∀ x : K, trace k t x = iteratedFDeriv ℝ k (f t) x
  spatialRegular : ∀ t ∈ s, ∀ x ∈ K, ContDiffAt ℝ n (f t) x

def CompactSpatialDerivativeTraces.of_le {K : Set E} [CompactSpace K] {s : Set ℝ}
    {n m : ℕ} {f : ℝ → E → F} (h : CompactSpatialDerivativeTraces K s n f) (hm : m ≤ n) :
    CompactSpatialDerivativeTraces K s m f where
  trace := h.trace
  parameterRegular := fun k hk => h.parameterRegular k (hk.trans hm)
  traceActual := fun k hk => h.traceActual k (hk.trans hm)
  spatialRegular := fun t ht x hx => (h.spatialRegular t ht x hx).of_le (by exact_mod_cast hm)

/-- Taking an actual spatial derivative shifts the derivative traces and
preserves the parameter regularity. -/
noncomputable def CompactSpatialDerivativeTraces.spatialDerivative {K : Set E} [CompactSpace K] {s : Set ℝ}
    {n : ℕ} {f : ℝ → E → F} (h : CompactSpatialDerivativeTraces K s (n+1) f) :
    CompactSpatialDerivativeTraces K s n (fun t => fderiv ℝ (f t)) := by
  let : NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let C (k : ℕ) := continuousMultilinearCurryRightEquiv' ℝ k E F
  let L (k : ℕ) : C(K,E [×(k+1)]→L[ℝ] F) →L[ℝ] C(K,E [×k]→L[ℝ] E →L[ℝ] F) :=
    compactTracePostcompose (K := K) (F := E [×(k+1)]→L[ℝ] F) (G := E [×k]→L[ℝ] E →L[ℝ] F)
      (C k).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun k t => L k (h.trace (k+1) t),?_,?_,?_⟩
  · intro k hk
    let : NormedAddCommGroup (E [×k]→L[ℝ] E →L[ℝ] F) := ContinuousMultilinearMap.normedAddCommGroup
    have hL : ContDiff ℝ 2 (L k) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 2) (E := C(K,E [×(k+1)]→L[ℝ] F))
        (F := C(K,E [×k]→L[ℝ] E →L[ℝ] F)) (L k)
    exact hL.contDiffOn.comp (h.parameterRegular (k+1) (by omega)) (mapsTo_univ _ _)
  · intro k hk t ht x
    change C k (h.trace (k+1) t x) = iteratedFDeriv ℝ k (fderiv ℝ (f t)) x
    rw [h.traceActual (k+1) (by omega) t ht x,iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
      (C k).apply_symm_apply]
  · intro t ht x hx
    exact (h.spatialRegular t ht x hx).fderiv_right (by norm_cast)

/-- The zeroth derivative trace gives the original finite family as a
parameter-dependent compact value trace. -/
noncomputable def CompactSpatialDerivativeTraces.valueTrace {K : Set E} [CompactSpace K] {s : Set ℝ}
    {n : ℕ} {f : ℝ → E → F} (h : CompactSpatialDerivativeTraces K s n f) (t : ℝ) : C(K,F) :=
  compactTracePostcompose (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
    (h.trace 0 t)

theorem CompactSpatialDerivativeTraces.valueTrace_regular {K : Set E} [CompactSpace K] {s : Set ℝ}
    {n : ℕ} {f : ℝ → E → F} (h : CompactSpatialDerivativeTraces K s n f) :
    ContDiffOn ℝ 2 h.valueTrace s :=
  (compactTracePostcompose (K := K)
    (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap).contDiff.contDiffOn.comp
    (h.parameterRegular 0 (Nat.zero_le n)) (mapsTo_univ _ _)

theorem CompactSpatialDerivativeTraces.valueTrace_eq {K : Set E} [CompactSpace K] {s : Set ℝ}
    {n : ℕ} {f : ℝ → E → F} (h : CompactSpatialDerivativeTraces K s n f) {t : ℝ} (ht : t ∈ s) (x : K) :
    h.valueTrace t x = f t x := by
  unfold CompactSpatialDerivativeTraces.valueTrace
  rw [compactTracePostcompose_apply,h.traceActual 0 (Nat.zero_le n) t ht x,iteratedFDeriv_zero_eq_comp]
  exact (continuousMultilinearCurryFin0 ℝ E F).apply_symm_apply (f t x)

/-- Joint regularity of a real-parameter family with two spatial derivative
traces. -/
theorem CompactSpatialDerivativeTraces.contDiffAt_joint_two {K : Set E} [CompactSpace K] {s : Set ℝ}
    {n : ℕ} {f : ℝ → E → F} (h : CompactSpatialDerivativeTraces K s n f) (hn : 2 ≤ n)
    (hs : IsOpen s) {δ : ℝ} (hδ : δ ∈ s) {x₀ : E} (hK : K ∈ 𝓝 x₀) :
    ContDiffAt ℝ 2 (fun p : ℝ × E => f p.1 p.2) (δ,x₀) := by
  let : NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let h₂ := h.of_le hn
  let h₁ := h₂.spatialDerivative
  let h₀ := h₁.spatialDerivative
  let H : CompactSpatialC2On K s f :=
    ⟨h₂.valueTrace,h₁.valueTrace,h₀.valueTrace,h₂.valueTrace_regular,
      h₁.valueTrace_regular.of_le (by norm_num),h₀.valueTrace_regular.continuousOn,
      (fun t ht => h₂.valueTrace_eq ht), (fun t ht => h₁.valueTrace_eq ht),
      (fun t ht => h₀.valueTrace_eq ht),h₂.spatialRegular⟩
  exact H.contDiffAt_joint hs hδ hK

/-- The same original trace data give the actual `Cⁿ` spatial regularity
of the first parameter variation. -/
theorem CompactSpatialDerivativeTraces.contDiffAt_parameterVariation {K : Set E} [CompactSpace K]
    {s : Set ℝ} {n : ℕ} {f : ℝ → E → F} (h : CompactSpatialDerivativeTraces K s n f)
    (hs : IsOpen s) {δ : ℝ} (hδ : δ ∈ s) {x₀ : E} (hK : K ∈ 𝓝 x₀) :
    ContDiffAt ℝ n (fun x => deriv (fun t => f t x) δ) x₀ :=
  contDiffAt_parameterVariation_of_compactSpatialDerivatives n hK h.trace (fun k => deriv (h.trace k) δ)
    (fun k hk => ((h.parameterRegular k hk).contDiffAt (hs.mem_nhds hδ)).differentiableAt (by norm_num) |>.hasDerivAt)
    (fun k hk => (show ∀ᶠ t in 𝓝 δ, t ∈ s from hs.mem_nhds hδ).mono (h.traceActual k hk))
    ((show ∀ᶠ t in 𝓝 δ, t ∈ s from hs.mem_nhds hδ).mono h.spatialRegular)

/-- Pointwise form of a finite spatial-norm family, with the compact
spatial set and open parameter neighborhood recorded in the data. -/
structure CompactSpatialDerivativeTracesAt (n : ℕ) (f : ℝ → E → F) (δ : ℝ) (x : E) where
  spatialDomain : Set E
  spatialCompact : CompactSpace spatialDomain
  spatialNeighborhood : spatialDomain ∈ 𝓝 x
  parameterDomain : Set ℝ
  parameterOpen : IsOpen parameterDomain
  parameterMember : δ ∈ parameterDomain
  data : let : CompactSpace spatialDomain := spatialCompact
    CompactSpatialDerivativeTraces spatialDomain parameterDomain n f

theorem CompactSpatialDerivativeTracesAt.contDiffAt_joint_two {n : ℕ} {f : ℝ → E → F}
    {δ : ℝ} {x : E} (h : CompactSpatialDerivativeTracesAt n f δ x) (hn : 2 ≤ n) :
    ContDiffAt ℝ 2 (fun p : ℝ × E => f p.1 p.2) (δ,x) := by
  let : CompactSpace h.spatialDomain := h.spatialCompact
  exact h.data.contDiffAt_joint_two hn h.parameterOpen h.parameterMember h.spatialNeighborhood

theorem CompactSpatialDerivativeTracesAt.contDiffAt_parameterVariation {n : ℕ} {f : ℝ → E → F}
    {δ : ℝ} {x : E} (h : CompactSpatialDerivativeTracesAt n f δ x) :
    ContDiffAt ℝ n (fun x => deriv (fun t => f t x) δ) x := by
  let : CompactSpace h.spatialDomain := h.spatialCompact
  exact h.data.contDiffAt_parameterVariation h.parameterOpen h.parameterMember h.spatialNeighborhood

/-- The finite spatial derivative of the first parameter variation is
the first parameter derivative of the original spatial derivative. This
uses the actual derivatives represented by the compact supremum traces. -/
theorem CompactSpatialDerivativeTracesAt.hasDerivAt_iteratedFDeriv {n : ℕ} {f : ℝ → E → F}
    {δ : ℝ} {x : E} (h : CompactSpatialDerivativeTracesAt n f δ x)
    (k : ℕ) (hk : k ≤ n) :
    HasDerivAt (fun t => iteratedFDeriv ℝ k (f t) x)
      (iteratedFDeriv ℝ k (fun y => deriv (fun t => f t y) δ) x) δ := by
  let : CompactSpace h.spatialDomain := h.spatialCompact
  let z : h.spatialDomain := ⟨x,mem_of_mem_nhds h.spatialNeighborhood⟩
  let T := h.data.trace
  have hNear : ∀ᶠ t in 𝓝 δ, t ∈ h.parameterDomain := h.parameterOpen.mem_nhds h.parameterMember
  have hD (j : ℕ) (hj : j ≤ n) : HasDerivAt (T j) (deriv (T j) δ) δ :=
    ((h.data.parameterRegular j hj).contDiffAt hNear).differentiableAt (by norm_num) |>.hasDerivAt
  have hT (j : ℕ) (hj : j ≤ n) := hNear.mono (h.data.traceActual j hj)
  have hV := (parameterVariation_of_compactSpatialDerivatives n h.spatialNeighborhood T
    (fun j => deriv (T j) δ) hD hT (hNear.mono h.data.spatialRegular)).2 k hk z.2
  let Eₖ := ContinuousMap.evalCLM ℝ (M := E [×k]→L[ℝ] F) z
  have hEval : HasDerivAt (fun t => Eₖ (T k t)) (Eₖ (deriv (T k) δ)) δ :=
    hasDerivAt_linear_comp (F := C(h.spatialDomain,E [×k]→L[ℝ] F))
      (G := E [×k]→L[ℝ] F) (f := T k) (δ := δ) Eₖ (hD k hk)
  have hEq : (fun t => iteratedFDeriv ℝ k (f t) x) =ᶠ[𝓝 δ] fun t => Eₖ (T k t) :=
    (hT k hk).mono (fun t ht => (ht z).symm)
  rw [hV]
  exact hEval.congr_of_eventuallyEq hEq

theorem CompactSpatialDerivativeTracesAt.iteratedFDeriv_parameterVariation {n : ℕ} {f : ℝ → E → F}
    {δ : ℝ} {x : E} (h : CompactSpatialDerivativeTracesAt n f δ x)
    (k : ℕ) (hk : k ≤ n) :
    iteratedFDeriv ℝ k (fun y => deriv (fun t => f t y) δ) x =
      deriv (fun t => iteratedFDeriv ℝ k (f t) x) δ :=
  (h.hasDerivAt_iteratedFDeriv k hk).deriv.symm

theorem CompactSpatialDerivativeTracesAt.contDiffAt_spatialSlice {n : ℕ} {f : ℝ → E → F}
    {δ : ℝ} {x : E} (h : CompactSpatialDerivativeTracesAt n f δ x) : ContDiffAt ℝ n (f δ) x := by
  let : CompactSpace h.spatialDomain := h.spatialCompact
  exact h.data.spatialRegular _ h.parameterMember _ (mem_of_mem_nhds h.spatialNeighborhood)

noncomputable def CompactSpatialDerivativeTracesAt.spatialDerivative {n : ℕ} {f : ℝ → E → F}
    {δ : ℝ} {x : E} (h : CompactSpatialDerivativeTracesAt (n+1) f δ x) :
    CompactSpatialDerivativeTracesAt n (fun t => fderiv ℝ (f t)) δ x := by
  let : CompactSpace h.spatialDomain := h.spatialCompact
  exact ⟨h.spatialDomain,h.spatialCompact,h.spatialNeighborhood,h.parameterDomain,
    h.parameterOpen,h.parameterMember,h.data.spatialDerivative⟩

end GarrenBoozer
