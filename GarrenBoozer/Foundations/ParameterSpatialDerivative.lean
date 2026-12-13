import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Filter Topology Asymptotics Set

namespace GarrenBoozer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint derivative of a real-parameter family from the continuous
parameter derivative field and the derivative of the reference spatial
slice. The uniform estimate follows from the mean value inequality. -/
theorem hasFDerivAt_of_parameter_spatial_derivatives {f : ℝ × E → F}
    {parameterDerivative : ℝ × E → F} {a : ℝ × E} {spatialDerivative : E →L[ℝ] F}
    (hParameter : ∀ᶠ p in 𝓝 a, HasDerivAt (fun t : ℝ => f (t,p.2)) (parameterDerivative p) p.1)
    (hContinuous : ContinuousAt parameterDerivative a)
    (hSpatial : HasFDerivAt (fun x : E => f (a.1,x)) spatialDerivative a.2) :
    HasFDerivAt f (((ContinuousLinearMap.fst ℝ ℝ E).smulRight (parameterDerivative a)) +
      spatialDerivative.comp (ContinuousLinearMap.snd ℝ ℝ E)) a := by
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  have hc₂ : 0 < c/2 := by positivity
  have hBall : ∀ᶠ p in 𝓝 a, ‖parameterDerivative p - parameterDerivative a‖ < c/2 :=
    (hContinuous.eventually (Metric.ball_mem_nhds (parameterDerivative a) hc₂)).mono
      (fun _ h => by simpa only [Metric.mem_ball,dist_eq_norm] using h)
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp (hParameter.and hBall)
  have hSpatialErr := continuous_snd.continuousAt.tendsto.eventually (hSpatial.isLittleO.bound hc₂)
  filter_upwards [Metric.ball_mem_nhds a hr,hSpatialErr] with p hp hs
  have hP : p.1 ∈ Metric.ball a.1 r ∧ p.2 ∈ Metric.ball a.2 r := by
    simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] using hp
  let f₁ := fun t : ℝ => f (t,p.2) - t • parameterDerivative a
  let L₁ := fun t : ℝ => parameterDerivative (t,p.2) - parameterDerivative a
  have hPair (t : ℝ) (ht : t ∈ Metric.ball a.1 r) : (t,p.2) ∈ Metric.ball a r := by
    simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at *
    exact ⟨ht,hP.2⟩
  have hDeriv (t : ℝ) (ht : t ∈ Metric.ball a.1 r) : HasDerivWithinAt f₁ (L₁ t) (Metric.ball a.1 r) t := by
    have hLinear : HasDerivAt (fun s : ℝ => s • parameterDerivative a) (parameterDerivative a) t := by
      have h := (((ContinuousLinearMap.id ℝ ℝ).smulRight (parameterDerivative a)).hasFDerivAt (x := t)).hasDerivAt
      change HasDerivAt (fun s : ℝ => s • parameterDerivative a) ((1 : ℝ) • parameterDerivative a) t at h
      simpa only [one_smul] using h
    exact (((hSub (hPair t ht)).1).sub hLinear).hasDerivWithinAt
  have hBound (t : ℝ) (ht : t ∈ Metric.ball a.1 r) : ‖L₁ t‖ ≤ c/2 :=
    (hSub (hPair t ht)).2.le
  have h1 : ‖f₁ p.1 - f₁ a.1‖ ≤ c/2 * ‖p.1-a.1‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hBound (convex_ball _ _) (Metric.mem_ball_self hr) hP.1
  have hEq : f p - f a - (((ContinuousLinearMap.fst ℝ ℝ E).smulRight (parameterDerivative a)) +
      spatialDerivative.comp (ContinuousLinearMap.snd ℝ ℝ E)) (p-a) =
        (f₁ p.1 - f₁ a.1) + (f (a.1,p.2) - f a - spatialDerivative (p.2-a.2)) := by
    change f p - f a - ((p.1-a.1) • parameterDerivative a + spatialDerivative (p.2-a.2)) = _
    rw [sub_smul]
    obtain ⟨p₁,p₂⟩ := p
    obtain ⟨a₁,a₂⟩ := a
    dsimp only [f₁]
    abel
  have hFst : ‖p.1-a.1‖ ≤ ‖p-a‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hSnd : ‖p.2-a.2‖ ≤ ‖p-a‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  change ‖f (a.1,p.2) - f a - spatialDerivative (p.2-a.2)‖ ≤ c/2 * ‖p.2-a.2‖ at hs
  rw [hEq]
  calc
    _ ≤ ‖f₁ p.1 - f₁ a.1‖ + ‖f (a.1,p.2) - f a - spatialDerivative (p.2-a.2)‖ := norm_add_le _ _
    _ ≤ c/2 * ‖p-a‖ + c/2 * ‖p-a‖ := add_le_add
      (h1.trans (mul_le_mul_of_nonneg_left hFst hc₂.le)) (hs.trans (mul_le_mul_of_nonneg_left hSnd hc₂.le))
    _ = c * ‖p-a‖ := by ring

/-- Finite joint differentiability follows if the two actual derivative
fields have the preceding finite order jointly. The hypotheses are
neighborhood hypotheses on the real parameter and the spatial slice. -/
theorem contDiffAt_succ_of_parameter_spatial_derivatives {f : ℝ × E → F}
    {parameterDerivative : ℝ × E → F} {a : ℝ × E} {spatialDerivative : ℝ × E → E →L[ℝ] F}
    (n : ℕ)
    (hParameter : ∀ᶠ p in 𝓝 a, HasDerivAt (fun t : ℝ => f (t,p.2)) (parameterDerivative p) p.1)
    (hSpatial : ∀ᶠ p in 𝓝 a, HasFDerivAt (fun x : E => f (p.1,x)) (spatialDerivative p) p.2)
    (hP : ContDiffAt ℝ n parameterDerivative a) (hS : ContDiffAt ℝ n spatialDerivative a)
    (hContinuous : ∀ᶠ p in 𝓝 a, ContinuousAt parameterDerivative p) :
    ContDiffAt ℝ (n+1) f a := by
  let L := fun p => (ContinuousLinearMap.fst ℝ ℝ E).smulRight (parameterDerivative p) +
    (spatialDerivative p).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hL : ContDiffAt ℝ n L a := (contDiffAt_const.smulRight hP).add (hS.clm_comp contDiffAt_const)
  have hDeriv : ∀ᶠ p in 𝓝 a, HasFDerivAt f (L p) p := by
    filter_upwards [eventually_eventually_nhds.2 hParameter,hContinuous,hSpatial] with p hp hc hs
    exact hasFDerivAt_of_parameter_spatial_derivatives hp hc hs
  exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨L,⟨_,hDeriv,fun _ e => e⟩,hL⟩

/-- A first-order version with explicit jointly continuous derivative
fields. -/
theorem contDiffAt_one_of_parameter_spatial_derivatives {f : ℝ × E → F}
    {parameterDerivative : ℝ × E → F} {a : ℝ × E} {spatialDerivative : ℝ × E → E →L[ℝ] F}
    (hParameter : ∀ᶠ p in 𝓝 a, HasDerivAt (fun t : ℝ => f (t,p.2)) (parameterDerivative p) p.1)
    (hSpatial : ∀ᶠ p in 𝓝 a, HasFDerivAt (fun x : E => f (p.1,x)) (spatialDerivative p) p.2)
    (hP : ∀ᶠ p in 𝓝 a, ContinuousAt parameterDerivative p)
    (hS : ∀ᶠ p in 𝓝 a, ContinuousAt spatialDerivative p) : ContDiffAt ℝ 1 f a := by
  have hP₀ : ContDiffAt ℝ (0 : ℕ) parameterDerivative a :=
    contDiffAt_zero.2 ⟨_,hP,fun _ hp => hp.continuousWithinAt⟩
  have hS₀ : ContDiffAt ℝ (0 : ℕ) spatialDerivative a :=
    contDiffAt_zero.2 ⟨_,hS,fun _ hp => hp.continuousWithinAt⟩
  simpa only [Nat.cast_zero,zero_add] using
    contDiffAt_succ_of_parameter_spatial_derivatives 0 hParameter hSpatial
      hP₀ hS₀ hP

end GarrenBoozer
