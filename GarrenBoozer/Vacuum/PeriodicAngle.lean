import GarrenBoozer.Vacuum.BoozerGeometricAngle
import Mathlib.Algebra.Ring.Periodic

open Filter Topology Set

namespace GarrenBoozer.Vacuum

/-- A continuous real lift advancing by one period under an input period
shift is surjective. -/
theorem surjective_of_angular_period {f : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hf : Continuous f) (hPeriod : ∀ s, f (s+P) = f s + P) : Function.Surjective f := by
  have hShift : Function.Periodic (fun s => f s - s) P := by
    intro s
    dsimp
    rw [hPeriod]
    ring
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (|t - f 0| / P)
  have hSize : |t - f 0| < n * P := (div_lt_iff₀ hP).mp hn
  have hp := hShift.nat_mul_eq n
  have hq := hShift.neg_nat_mul n 0
  simp only [zero_add,sub_zero] at hq
  have hnP : 0 ≤ n * P := by positivity
  have hOrder : -(n * P) ≤ n * P := by linarith
  apply Set.mem_range.mp
  apply Set.image_subset_range _ _ (intermediate_value_Icc hOrder hf.continuousOn ?_)
  constructor
  · linarith [(abs_lt.mp hSize).1]
  · linarith [(abs_lt.mp hSize).2]

/-- The inverse of the angular lift at a fixed parameter and transverse
label. The existence and regularity conditions are in the gluing theorem. -/
noncomputable def periodicAngularInverse {E : Type*} (angle : E × ℝ → ℝ) (p : E × ℝ) : ℝ :=
  Function.invFun (fun s => angle (p.1,s)) p.2

/-- Local angular inverses glue to one periodic inverse on an angular lift
with positive derivative, preserving every non-angular coordinate. -/
theorem periodicAngularInverse_glues {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {angle : E × ℝ → ℝ} {x₀ : E} {P : ℝ} (hP : 0 < P)
    (hPeriod : ∀ x s, angle (x,s+P) = angle (x,s) + P)
    (hGlobal : ∀ᶠ x in 𝓝 x₀, Continuous (fun s => angle (x,s)) ∧
      ∀ t, 0 < deriv (fun s => angle (x,s)) t)
    (hAngle : ∀ s, ContDiffAt ℝ 2 angle (x₀,s)) :
    let label := periodicAngularInverse angle
    (∀ᶠ x in 𝓝 x₀, ∀ t, angle (x,label (x,t)) = t ∧
      label (x,angle (x,t)) = t ∧ label (x,t+P) = label (x,t)+P) ∧
    ∀ t, ContDiffAt ℝ 2 label (x₀,t) := by
  classical
  let label := periodicAngularInverse angle
  have hInv : ∀ᶠ x in 𝓝 x₀, Function.Injective (fun s => angle (x,s)) ∧
      ∀ t, angle (x,label (x,t)) = t := by
    filter_upwards [hGlobal] with x hx
    exact ⟨(strictMono_of_deriv_pos hx.2).injective,
      Function.rightInverse_invFun (surjective_of_angular_period hP hx.1 (hPeriod x))⟩
  refine ⟨?_,?_⟩
  · filter_upwards [hInv] with x hx t
    refine ⟨hx.2 t,hx.1 (hx.2 (angle (x,t))),hx.1 ?_⟩
    change angle (x,label (x,t+P)) = angle (x,label (x,t)+P)
    rw [hx.2,hPeriod,hx.2]
  · intro t
    let s := label (x₀,t)
    have hs : angle (x₀,s) = t := hInv.self_of_nhds.2 t
    have hSlice : HasDerivAt (fun σ : ℝ => (x₀,σ)) ((0 : E),(1 : ℝ)) s := by
      simpa using (hasDerivAt_const s x₀).prodMk (hasDerivAt_id s)
    have hDeriv := ((hAngle s).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hSlice
    have hPos : fderiv ℝ angle (x₀,s) (0,1) ≠ 0 := by
      rw [← hDeriv.deriv]
      exact ((hGlobal.self_of_nhds).2 s).ne'
    obtain ⟨ψ,_,hψ,hψRight,_,_⟩ := localAngleReparametrizationAt (hAngle s) hPos
    rw [hs] at hψ hψRight
    apply hψ.congr_of_eventuallyEq
    have hInvLift := (continuous_fst.continuousAt (x := (x₀,t))).tendsto.eventually hInv
    filter_upwards [hInvLift,hψRight] with p hin hR
    exact hin.1 ((hin.2 p.2).trans hR.symm)

/-- Existence form of the periodic angular gluing theorem. -/
theorem periodicAngleReparametrization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {angle : E × ℝ → ℝ} {x₀ : E} {P : ℝ} (hP : 0 < P)
    (hPeriod : ∀ x s, angle (x,s+P) = angle (x,s) + P)
    (hGlobal : ∀ᶠ x in 𝓝 x₀, Continuous (fun s => angle (x,s)) ∧
      ∀ t, 0 < deriv (fun s => angle (x,s)) t)
    (hAngle : ∀ s, ContDiffAt ℝ 2 angle (x₀,s)) :
    ∃ label : E × ℝ → ℝ,
      (∀ᶠ x in 𝓝 x₀, ∀ t, angle (x,label (x,t)) = t ∧
        label (x,angle (x,t)) = t ∧ label (x,t+P) = label (x,t)+P) ∧
      ∀ t, ContDiffAt ℝ 2 label (x₀,t) :=
  ⟨periodicAngularInverse angle,periodicAngularInverse_glues hP hPeriod hGlobal hAngle⟩

/-- A periodic property which holds near every point of the reference
circle holds in a single family neighborhood for the whole circle. -/
theorem eventually_forall_of_periodic {E : Type*} [TopologicalSpace E]
    {predicate : E × ℝ → Prop} {x₀ : E} {P : ℝ} (hP : 0 < P)
    (hPeriod : ∀ x, Function.Periodic (fun t => predicate (x,t)) P)
    (hNear : ∀ t, ∀ᶠ p in 𝓝 (x₀,t), predicate p) :
    ∀ᶠ x in 𝓝 x₀, ∀ t, predicate (x,t) := by
  let K := Icc (0 : ℝ) P
  have hK : IsCompact K := isCompact_Icc
  have h : {p | predicate p} ∈ (𝓝 x₀) ×ˢ 𝓝ˢ K := by
    rw [hK.prod_nhdsSet_eq_biSup]
    simp only [mem_iSup]
    intro t ht
    rw [← nhds_prod_eq]
    exact hNear t
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp h
  filter_upwards [hU] with x hx t
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hP t 0
  have ht : t - k • P ∈ K := by
    apply Ico_subset_Icc_self
    simpa only [zero_add] using hk
  have hp := hUV (show (x,t-k • P) ∈ U ×ˢ V from ⟨hx,subset_of_mem_nhdsSet hV ht⟩)
  exact ((hPeriod x).sub_zsmul_eq k (x := t)).mp hp

/-- The strictly positive reference angular derivative persists uniformly
on a whole circle. The monotonicity needed for periodic gluing therefore
follows from the reference slice and finite joint regularity. -/
theorem eventually_positive_angularDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {angle : E × ℝ → ℝ} {x₀ : E} {P : ℝ} (hP : 0 < P)
    (hPeriod : ∀ x s, angle (x,s+P) = angle (x,s) + P)
    (hAngle : ∀ s, ContDiffAt ℝ 2 angle (x₀,s))
    (hPositive : ∀ s, 0 < fderiv ℝ angle (x₀,s) (0,1)) :
    ∀ᶠ x in 𝓝 x₀, Continuous (fun s => angle (x,s)) ∧
      ∀ t, 0 < deriv (fun s => angle (x,s)) t := by
  have hPos : ∀ᶠ x in 𝓝 x₀, ∀ t, 0 < deriv (fun s => angle (x,s)) t := by
    apply eventually_forall_of_periodic (predicate := fun p =>
      0 < deriv (fun s => angle (p.1,s)) p.2) hP
    · intro x t
      have he := congrArg (fun f : ℝ → ℝ => deriv f t) (funext (hPeriod x))
      rw [deriv_comp_add_const (fun s => angle (x,s)) P t,
        deriv_add_const (f := fun s => angle (x,s)) P] at he
      exact congrArg (0 < ·) he
    · intro t
      have hF := (hAngle t).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      let L := ContinuousLinearMap.apply ℝ ℝ ((0 : E),(1 : ℝ))
      have hp : ContinuousAt (L ∘ fderiv ℝ angle) (x₀,t) :=
        L.continuous.continuousAt.comp hF.continuousAt
      have hPosNear : ∀ᶠ p in 𝓝 (x₀,t), 0 < fderiv ℝ angle p (0,1) :=
        hp.eventually (Ioi_mem_nhds (hPositive t))
      filter_upwards [hPosNear,(hAngle t).eventually (by norm_num)] with p hpos hdiff
      have hS : HasDerivAt (fun s : ℝ => (p.1,s)) ((0 : E),(1 : ℝ)) p.2 := by
        simpa using (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have hd := (hdiff.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2 hS
      change 0 < deriv (fun s => angle (p.1,s)) p.2
      exact hd.deriv.symm ▸ hpos
  filter_upwards [hPos] with x hx
  have hD : Differentiable ℝ (fun s => angle (x,s)) := fun t =>
    differentiableAt_of_deriv_ne_zero (hx t).ne'
  exact ⟨hD.continuous,hx⟩

end GarrenBoozer.Vacuum
