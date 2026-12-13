import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.ContinuousMap.Compact

/-! Differentiation in the uniform norm for a family of continuous traces
on a compact parameter space. -/

namespace GarrenBoozer

open Asymptotics Filter Set
open scoped Topology

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable section

/-- Evaluation of a continuous trace of continuous linear maps at a common
vector, as a continuous linear map into the trace space. -/
def compactTraceLinear (A : C(K, E →L[ℝ] V)) : E →L[ℝ] C(K, V) :=
  ({ toFun := fun v => ⟨fun k => A k v, A.continuous.clm_apply continuous_const⟩
     map_add' := fun u v => by ext k; simp
     map_smul' := fun c v => by ext k; simp } : E →ₗ[ℝ] C(K, V)).mkContinuous ‖A‖ (fun v => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro k
      exact ((A k).le_opNorm v).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm k) (norm_nonneg _)))

@[simp] theorem compactTraceLinear_apply (A : C(K, E →L[ℝ] V)) (v : E) (k : K) :
    compactTraceLinear A v k = A k v := rfl

/-- The construction is bounded as a function of the derivative data. -/
def compactTraceDerivative : C(K, E →L[ℝ] V) →L[ℝ] (E →L[ℝ] C(K, V)) := by
  let L : C(K, E →L[ℝ] V) →ₗ[ℝ] (E →L[ℝ] C(K, V)) :=
    { toFun := compactTraceLinear
      map_add' := fun A B => by ext v k; simp
      map_smul' := fun c A => by ext v k; simp }
  exact L.mkContinuous 1 (fun (A : C(K, E →L[ℝ] V)) => by
    change ‖compactTraceLinear A‖ ≤ 1 * ‖A‖
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound (compactTraceLinear A) (norm_nonneg A) ?_
    intro v
    apply (ContinuousMap.norm_le (compactTraceLinear A v) (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
    intro k
    exact ((A k).le_opNorm v).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm k) (norm_nonneg _)))

/-- A continuous derivative trace and the actual pointwise derivative
give the Fréchet derivative in the uniform norm. -/
theorem hasFDerivAt_compactTrace {F : E → C(K, V)} {A : E → C(K, E →L[ℝ] V)}
    {x : E} (hA : ContinuousAt A x)
    (hF : ∀ᶠ y in 𝓝 x, ∀ k, HasFDerivAt (fun v => F v k) (A y k) y) :
    HasFDerivAt F (compactTraceLinear (A x)) x := by
  letI : NormedAddCommGroup (E →L[ℝ] V) := ContinuousLinearMap.toNormedAddCommGroup
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hb : ∀ᶠ y in 𝓝 x, ‖A y - A x‖ ≤ ε := by
    have hsub : Continuous (fun z : C(K, E →L[ℝ] V) => z-A x) :=
      continuous_id.sub continuous_const
    have hnorm : Continuous (fun z : C(K, E →L[ℝ] V) => ‖z‖) := continuous_norm
    have hn : Continuous (fun z : C(K, E →L[ℝ] V) => ‖z - A x‖) := hnorm.comp hsub
    have hv := (hn.continuousAt.comp hA).tendsto
    have hh : ∀ᶠ y in 𝓝 x, ‖A y-A x‖ < ε := hv.eventually (Iio_mem_nhds (by simpa using hε))
    exact hh.mono (fun _ hy => hy.le)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hF.and hb)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro k
  have hfk : ∀ z ∈ Metric.ball x r, HasFDerivWithinAt (fun v => F v k) (A z k)
      (Metric.ball x r) z := fun z hz => ((hsub hz).1 k).hasFDerivWithinAt
  have hAk : ∀ z ∈ Metric.ball x r, ‖A z k - A x k‖ ≤ ε := by
    intro z hz
    exact ((A z - A x).norm_coe_le_norm k).trans (hsub hz).2
  simpa only [ContinuousMap.sub_apply, compactTraceLinear_apply] using
    (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le' hfk hAk
      (Metric.mem_ball_self hr) hy

/-- Successive pointwise derivatives with jointly continuous traces lift
to finite differentiability in the uniform norm. -/
theorem contDiffOn_compactTrace_succ {F : E → C(K, V)} {A : E → C(K, E →L[ℝ] V)}
    {s : Set E} {n : ℕ} (hs : IsOpen s) (hA : ContDiffOn ℝ (n : WithTop ℕ∞) A s)
    (hF : ∀ y ∈ s, ∀ k, HasFDerivAt (fun v => F v k) (A y k) y) :
    ContDiffOn ℝ ((n : WithTop ℕ∞)+1) F s := by
  have hd (y : E) (hy : y ∈ s) : HasFDerivAt F (compactTraceLinear (A y)) y :=
    hasFDerivAt_compactTrace (hA.continuousOn.continuousAt (hs.mem_nhds hy))
      ((show ∀ᶠ z in 𝓝 y, z ∈ s from hs.mem_nhds hy).mono (fun z hz => hF z hz))
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have he : ContDiffOn ℝ (n : WithTop ℕ∞) (compactTraceDerivative ∘ A) s :=
    (compactTraceDerivative.contDiff.contDiffOn (s := univ)).comp hA (mapsTo_univ _ _)
  exact he.congr (fun y hy => (hd y hy).fderiv)

theorem contDiffOn_compactTrace_two {F : E → C(K, V)}
    {A : E → C(K, E →L[ℝ] V)} {B : E → C(K, E →L[ℝ] (E →L[ℝ] V))}
    {s : Set E} (hs : IsOpen s)
    (hB : ContinuousOn (Function.uncurry (fun v k => B v k)) (s ×ˢ univ))
    (hA : ∀ y ∈ s, ∀ k, HasFDerivAt (fun v => A v k) (B y k) y)
    (hF : ∀ y ∈ s, ∀ k, HasFDerivAt (fun v => F v k) (A y k) y) :
    ContDiffOn ℝ 2 F s := by
  letI : NormedAddCommGroup (E →L[ℝ] V) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] V)) := ContinuousLinearMap.toNormedAddCommGroup
  have hc : ContDiffOn ℝ (0 : WithTop ℕ∞) B s :=
    contDiffOn_zero.mpr (ContinuousMap.continuousOn_of_continuousOn_uncurry B hB)
  have h₁ : ContDiffOn ℝ (1 : WithTop ℕ∞) A s := by
    simpa using contDiffOn_compactTrace_succ hs hc hA
  have h₂ := contDiffOn_compactTrace_succ (n := 1) hs h₁ hF
  convert h₂ using 1
  norm_num

end

end GarrenBoozer
