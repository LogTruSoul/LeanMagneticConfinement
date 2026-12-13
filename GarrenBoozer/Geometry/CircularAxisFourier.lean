import GarrenBoozer.Geometry.CircularAxisFamilyVariation
import GarrenBoozer.NearAxis.ToroidalAxisTraces
import GarrenBoozer.NearAxis.UniformAmplitude
import GarrenBoozer.Vacuum.PeriodicVacuumTraces
import GarrenBoozer.Vacuum.ChartFamilyBounds

namespace GarrenBoozer.Geometry

open Filter Topology AddCircle Matrix NearAxis Set

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem periodic_iteratedDeriv {f : ℝ → ℝ} {P : ℝ}
    (h : Function.Periodic f P) (k : ℕ) : Function.Periodic (iteratedDeriv k f) P := by
  intro t
  calc
    iteratedDeriv k f (t + P) = iteratedDeriv k (fun z => f (z + P)) t :=
      congrFun (iteratedDeriv_comp_add_const (n := k) (f := f) (s := P)).symm t
    _ = iteratedDeriv k f t := congrFun (congrArg (iteratedDeriv k) (funext h)) t

private theorem periodic_realTrace {f : ℝ → ℝ} (hf : Continuous f)
    (h : Function.Periodic f (2 * Real.pi)) :
    ∃ A : Vacuum.ToroidalTrace, ∀ t : ℝ, A (t : AddCircle (2 * Real.pi)) = (f t : ℂ) :=
  Vacuum.continuousTrace_of_periodic (by positivity) (Complex.continuous_ofReal.comp hf)
    (fun t => congrArg Complex.ofReal (h t))

/-- The coefficient of a genuine finite spatial derivative is obtained by multiplying
by the Fourier frequency once for each derivative. -/
theorem circularAngularMode_iteratedDeriv {f : ℝ → ℝ} {k : ℕ} (m : ℤ)
    (hf : ContDiff ℝ k f) (h : Function.Periodic f (2 * Real.pi)) :
    Vacuum.geometricAngularMode m (iteratedDeriv k f) =
      ((m : ℂ) * Complex.I)^k * Vacuum.geometricAngularMode m f := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hf₀ : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hd : Differentiable ℝ (iteratedDeriv k f) := hf.differentiable_iteratedDeriv' k
    obtain ⟨A, hA⟩ := periodic_realTrace hd.continuous (periodic_iteratedDeriv h k)
    obtain ⟨D, hD⟩ := periodic_realTrace (hf.continuous_iteratedDeriv' (k+1))
      (periodic_iteratedDeriv h (k+1))
    have hWeak : WeakToroidalDerivative A D := by
      apply Vacuum.weakToroidalDerivative_of_hasDerivAt
      intro t
      rw [funext hA, hD t, iteratedDeriv_succ]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt
    have hMode := fourierCoeff_weakToroidalDerivative hWeak m
    rw [Vacuum.angularMultiplier, ← fourierCoefficientCLM_apply, ← fourierCoefficientCLM_apply,
      Vacuum.traceMode_eq_geometricAngularMode m hA,
      Vacuum.traceMode_eq_geometricAngularMode m hD] at hMode
    rw [hMode, ih hf₀, pow_succ]
    ring

private theorem circularAngularMode_add {f g : ℝ → ℝ} (m : ℤ)
    (hf : Continuous f) (hg : Continuous g)
    (hfP : Function.Periodic f (2 * Real.pi)) (hgP : Function.Periodic g (2 * Real.pi)) :
    Vacuum.geometricAngularMode m (f+g) =
      Vacuum.geometricAngularMode m f + Vacuum.geometricAngularMode m g := by
  obtain ⟨F, hF⟩ := periodic_realTrace hf hfP
  obtain ⟨G, hG⟩ := periodic_realTrace hg hgP
  rw [← Vacuum.traceMode_eq_geometricAngularMode m (A := F) hF,
    ← Vacuum.traceMode_eq_geometricAngularMode m (A := G) hG,
    ← map_add]
  symm
  apply Vacuum.traceMode_eq_geometricAngularMode
  intro t
  simp [hF t,hG t]

private theorem circularAngularMode_neg {f : ℝ → ℝ} (m : ℤ)
    (hf : Continuous f) (hfP : Function.Periodic f (2 * Real.pi)) :
    Vacuum.geometricAngularMode m (-f) = -Vacuum.geometricAngularMode m f := by
  obtain ⟨F, hF⟩ := periodic_realTrace hf hfP
  rw [← Vacuum.traceMode_eq_geometricAngularMode m hF, ← map_neg]
  symm
  apply Vacuum.traceMode_eq_geometricAngularMode
  intro t
  simp [hF t]

private theorem circularDisplacementComponents_periodic {η : ℝ → Vec3 ℝ}
    (hη : Function.Periodic η (2 * Real.pi)) :
    Function.Periodic (circularDisplacementComponents η) (2 * Real.pi) := by
  intro t
  have hCos (s : ℝ) : Real.cos (s - 2 * Real.pi) = Real.cos s := by
    calc
      Real.cos (s - 2 * Real.pi) = Real.cos ((s - 2 * Real.pi) + 2 * Real.pi) :=
        (Real.cos_add_two_pi _).symm
      _ = Real.cos s := by congr 1; ring
  have hSin (s : ℝ) : Real.sin (s - 2 * Real.pi) = Real.sin s := by
    calc
      Real.sin (s - 2 * Real.pi) = Real.sin ((s - 2 * Real.pi) + 2 * Real.pi) :=
        (Real.sin_add_two_pi _).symm
      _ = Real.sin s := by congr 1; ring
  have hShift : -(t + 2 * Real.pi) = -t - 2 * Real.pi := by ring
  simp [circularDisplacementComponents,toroidalRotation,hη t,hShift,hCos,hSin]

private theorem parameterVariation_periodic {γ : ℝ → ℝ → Vec3 ℝ} {T : ℝ}
    (hPeriod : ∀ᶠ δ in 𝓝 0, Function.Periodic (γ δ) T) :
    Function.Periodic (fun t => deriv (fun δ => γ δ t) 0) T := by
  intro t
  have he : (fun δ => γ δ (t + T)) =ᶠ[𝓝 0] fun δ => γ δ t :=
    hPeriod.mono (fun δ hδ => hδ t)
  exact he.deriv_eq

/-- The actual first variations of curvature and torsion of a periodic circular-axis
family have the manuscript's multipliers at every signed integer mode. The angular
coordinate is the original one carried by the family. -/
theorem curveAxis_curvatureTorsion_mode_of_compactFamily
    {γ : ℝ → ℝ → Vec3 ℝ} (hRef : γ 0 = circleRadial)
    (hTrace : ∀ t : ℝ, CompactSpatialDerivativeTracesAt 3 γ 0 t)
    (hRegular : ∀ t : ℝ, ∀ᶠ δ in 𝓝 0,
      0 < deriv (γ δ) t ⬝ᵥ deriv (γ δ) t ∧
      0 < deriv (curveAxisTangent (γ δ)) t ⬝ᵥ deriv (curveAxisTangent (γ δ)) t)
    (hPeriod : ∀ᶠ δ in 𝓝 0, Function.Periodic (γ δ) (2 * Real.pi)) (m : ℤ) :
    let η := fun θ => deriv (fun δ => γ δ θ) 0
    let F := fun θ => circularDisplacementComponents η θ 0
    let G := fun θ => circularDisplacementComponents η θ 2
    let d := (m : ℂ) * Complex.I
    Vacuum.geometricAngularMode m (fun t => deriv (fun δ => curveAxisCurvature (γ δ) t) 0) =
        ((m : ℂ)^2-1) * Vacuum.geometricAngularMode m F ∧
      Vacuum.geometricAngularMode m (fun t => deriv (fun δ => curveAxisTorsion (γ δ) t) 0) =
        d * (1-(m : ℂ)^2) * Vacuum.geometricAngularMode m G := by
  intro η F G d
  have hη : ContDiff ℝ 3 η :=
    contDiff_iff_contDiffAt.mpr (fun t => (hTrace t).contDiffAt_parameterVariation)
  have hηP : Function.Periodic η (2 * Real.pi) := parameterVariation_periodic hPeriod
  have hDP := circularDisplacementComponents_periodic hηP
  have hFP : Function.Periodic F (2 * Real.pi) := fun t => congrFun (hDP t) 0
  have hGP : Function.Periodic G (2 * Real.pi) := fun t => congrFun (hDP t) 2
  have hD := contDiff_pi.mp (circularDisplacementComponents_contDiff hη)
  have hF : ContDiff ℝ 3 F := hD 0
  have hG : ContDiff ℝ 3 G := hD 2
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hG₁ : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hK : (fun t => deriv (fun δ => curveAxisCurvature (γ δ) t) 0) =
      -(iteratedDeriv 2 F + F) := by
    funext t
    change deriv (fun δ => curveAxisCurvature (γ δ) t) 0 = -(iteratedDeriv 2 F t + F t)
    rw [(curveAxis_curvatureTorsion_firstVariation hRef hTrace hRegular t).1.deriv]
    ring
  have hT : (fun t => deriv (fun δ => curveAxisTorsion (γ δ) t) 0) =
      iteratedDeriv 3 G + iteratedDeriv 1 G := by
    funext t
    exact (curveAxis_curvatureTorsion_firstVariation hRef hTrace hRegular t).2.deriv
  have hF₂c := hF₂.continuous_iteratedDeriv' 2
  have hG₃c := hG.continuous_iteratedDeriv' 3
  have hG₁c := hG₁.continuous_iteratedDeriv' 1
  have hd₂ : d^2 = -(m : ℂ)^2 := by
    dsimp [d]
    rw [mul_pow, Complex.I_sq]
    ring
  constructor
  · rw [hK, circularAngularMode_neg m (hF₂c.add hF.continuous)
      (fun t => congrArg₂ (· + ·) (periodic_iteratedDeriv hFP 2 t) (hFP t)),
      circularAngularMode_add m hF₂c hF.continuous (periodic_iteratedDeriv hFP 2) hFP,
      circularAngularMode_iteratedDeriv m hF₂ hFP]
    change -(d^2 * _ + _) = _
    rw [hd₂]
    ring
  · rw [hT, circularAngularMode_add m hG₃c hG₁c (periodic_iteratedDeriv hGP 3) (periodic_iteratedDeriv hGP 1),
      circularAngularMode_iteratedDeriv m hG hGP,circularAngularMode_iteratedDeriv m hG₁ hGP]
    change d^3 * _ + d^1 * _ = _
    rw [show d^3 = d*d^2 by ring, hd₂]
    ring

private def compactTracePullback {K J V : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace J] [CompactSpace J] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : C(J,K)) : C(K,V) →L[ℝ] C(J,V) := by
  let L : C(K,V) →ₗ[ℝ] C(J,V) :=
    { toFun := fun f => f.comp j
      map_add' := fun _ _ => ContinuousMap.ext (fun _ => rfl)
      map_smul' := fun _ _ => ContinuousMap.ext (fun _ => rfl) }
  refine L.mkContinuous 1 (fun f => (ContinuousMap.norm_le _ (by positivity)).mpr (fun x => ?_))
  change ‖f (j x)‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using f.norm_coe_le_norm (j x)

/-- A finite compact trace tower can be restricted along a continuous linear
coordinate inclusion with finite-dimensional source. -/
def compactSpatialTraces_comp_linear {E D V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → D → V} {δ : ℝ} {x : E} {n : ℕ} (L : E →L[ℝ] D)
    (h : CompactSpatialDerivativeTracesAt n f δ (L x)) :
    CompactSpatialDerivativeTracesAt n (fun α => f α ∘ L) δ x := by
  let : CompactSpace h.spatialDomain := h.spatialCompact
  have hpre : L ⁻¹' h.spatialDomain ∈ 𝓝 x :=
    L.continuous.continuousAt.preimage_mem_nhds h.spatialNeighborhood
  let ex := Metric.mem_nhds_iff.mp hpre
  let ε := Classical.choose ex
  have hε := (Classical.choose_spec ex).1
  have hsub := (Classical.choose_spec ex).2
  let K := Metric.closedBall x (ε/2)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK : K ⊆ L ⁻¹' h.spatialDomain :=
    (Metric.closedBall_subset_ball (by linarith : ε/2 < ε)).trans hsub
  let j : C(K,h.spatialDomain) := ⟨fun y => ⟨L y.val,hK y.property⟩,
    (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let P (k : ℕ) : (D [×k]→L[ℝ] V) →L[ℝ] (E [×k]→L[ℝ] V) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
  let A (k : ℕ) : ℝ → C(K,E [×k]→L[ℝ] V) :=
    compactTracePostcompose (P k) ∘ compactTracePullback j ∘ h.data.trace k
  refine ⟨K,inferInstance,Metric.closedBall_mem_nhds _ (by positivity),h.parameterDomain,
    h.parameterOpen,h.parameterMember,⟨A,?_,?_,?_⟩⟩
  · intro k hk
    exact (compactTracePostcompose (K := K) (P k)).contDiff.comp_contDiffOn
      ((compactTracePullback (V := D [×k]→L[ℝ] V) j).contDiff.comp_contDiffOn
        (h.data.parameterRegular k hk))
  · intro k hk α hα y
    have hs := h.data.spatialRegular α hα (L y.val) (hK y.property)
    change compactTracePostcompose (P k) ((h.data.trace k α).comp j) y = _
    rw [compactTracePostcompose_apply,ContinuousMap.comp_apply,h.data.traceActual k hk α hα (j y)]
    exact (iteratedFDeriv_comp_linear_at L k (hs.of_le (by exact_mod_cast hk))).symm
  · intro α hα y hy
    exact (h.data.spatialRegular α hα (L y) (hK hy)).comp y L.contDiff.contDiffAt

/-- The ordinary angular axis curve inherits a finite compact trace tower
from the original Cartesian Boozer chart. -/
def diskAxisTrace_of_spatialTrace {X : ℝ → Vec3 ℝ → Vec3 ℝ}
    {δ t : ℝ} {n : ℕ} (h : CompactSpatialDerivativeTracesAt n X δ (transverseSlice t 0)) :
    CompactSpatialDerivativeTracesAt n (fun α => diskAxisCurve (X α)) δ t := by
  let L : ℝ →L[ℝ] Vec3 ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight basisPhi
  have hL (s : ℝ) : L s = transverseSlice s 0 := by
    change s • basisPhi = transverseInclusion 0 + s • basisPhi
    simp
  have he : (fun α => X α ∘ L) = (fun α => diskAxisCurve (X α)) := by
    funext α s
    exact congrArg (X α) (hL s)
  rw [← he]
  exact compactSpatialTraces_comp_linear L ((hL t).symm ▸ h)

/-- A toroidally periodic compact chart over one full angular period gives
local finite angular derivative traces at every point on the lifted axis. -/
def compactDiskAxisTraces_of_periodicFamily {T : ℝ} [Fact (0 < T)]
    {C : Set (Vec3 ℝ)} [CompactSpace C] {s : Set ℝ} {n : ℕ}
    {X : ℝ → Vec3 ℝ → Vec3 ℝ} (hX : CompactSpatialDerivativeTraces C s n X)
    (hs : IsOpen s) {δ₀ : ℝ} (hδ₀ : δ₀ ∈ s) (t : ℝ)
    (hC : ∀ θ ∈ Icc (0 : ℝ) T, transverseSlice θ 0 ∈ C)
    (hSlice : ∀ δ ∈ s, ∀ θ, ContDiffAt ℝ n (X δ) (transverseSlice θ 0))
    (hPer : ∀ δ ∈ s, ∀ θ,
      (fun z => X δ (T • basisPhi + z)) =ᶠ[𝓝 (transverseSlice θ 0)] X δ) :
    CompactSpatialDerivativeTracesAt n (fun δ => diskAxisCurve (X δ)) δ₀ t := by
  let D (k : ℕ) (hk : k ≤ n) :=
    Classical.choose (axisDerivativeTrace_of_compactSpatialFamily hX k hk hC hPer)
  have hD (k : ℕ) (hk : k ≤ n) : ContDiffOn ℝ 2 (D k hk) s ∧
      ∀ δ ∈ s, ∀ θ : ℝ, D k hk δ (θ : AddCircle T) =
        iteratedFDeriv ℝ k (X δ) (transverseSlice θ 0) :=
    Classical.choose_spec (axisDerivativeTrace_of_compactSpatialFamily hX k hk hC hPer)
  let C₁ := Metric.closedBall t 1
  let : CompactSpace C₁ := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let j : C(C₁,AddCircle T) := ⟨fun θ => (θ.val : AddCircle T),
    (AddCircle.continuous_mk' T).comp continuous_subtype_val⟩
  let L : ℝ →L[ℝ] Vec3 ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight basisPhi
  have hL (θ : ℝ) : L θ = transverseSlice θ 0 := by
    change θ • basisPhi = transverseInclusion 0 + θ • basisPhi
    simp
  have hLine (δ : ℝ) : diskAxisCurve (X δ) = X δ ∘ L :=
    funext (fun θ => congrArg (X δ) (hL θ).symm)
  let P (k : ℕ) : (Vec3 ℝ [×k]→L[ℝ] Vec3 ℝ) →L[ℝ] (ℝ [×k]→L[ℝ] Vec3 ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
  let A (k : ℕ) : ℝ → C(C₁,ℝ [×k]→L[ℝ] Vec3 ℝ) := fun δ =>
    if hk : k ≤ n then
      compactTracePostcompose (P k) (compactTracePullback j (D k hk δ))
    else 0
  refine ⟨C₁,inferInstance,Metric.closedBall_mem_nhds _ one_pos,s,hs,hδ₀,⟨A,?_,?_,?_⟩⟩
  · intro k hk
    simp only [A,dite_eq_left hk]
    exact (compactTracePostcompose (K := C₁) (P k)).contDiff.comp_contDiffOn
      ((compactTracePullback (V := Vec3 ℝ [×k]→L[ℝ] Vec3 ℝ) j).contDiff.comp_contDiffOn
        (hD k hk).1)
  · intro k hk δ hδ θ
    simp only [A,dite_eq_left hk,compactTracePostcompose_apply]
    change P k (D k hk δ (θ.val : AddCircle T)) =
      iteratedFDeriv ℝ k (diskAxisCurve (X δ)) θ.val
    rw [(hD k hk).2 δ hδ θ.val,hLine δ,← hL θ.val]
    have hDiff : ContDiffAt ℝ k (X δ) (L θ.val) := by
      rw [hL]
      exact (hSlice δ hδ θ.val).of_le (by exact_mod_cast hk)
    exact (iteratedFDeriv_comp_linear_at L k hDiff).symm
  · exact fun δ hδ θ _ => contDiffAt_diskAxisCurve (hSlice δ hδ θ)

private theorem uniformTrace_variation_mode {f : ℝ → ℝ → ℝ}
    {A : ℝ → Vacuum.ToroidalTrace} (hA : ContDiffAt ℝ 2 A 0)
    (hf : ∀ t : ℝ, DifferentiableAt ℝ (fun δ => f δ t) 0)
    (he : ∀ᶠ δ in 𝓝 0, ∀ t : ℝ, A δ (t : AddCircle (2*Real.pi)) = (f δ t : ℂ)) (m : ℤ) :
    fourierCoefficientCLM m (uniformParameterAmplitude A 0).linear =
      Vacuum.geometricAngularMode m (fun t => deriv (fun δ => f δ t) 0) := by
  apply Vacuum.traceMode_eq_geometricAngularMode
  intro t
  let E : Vacuum.ToroidalTrace →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ (t : AddCircle (2*Real.pi))
  have ht : (fun δ => E (A δ)) =ᶠ[𝓝 0] fun δ => Complex.ofRealCLM (f δ t) :=
    he.mono (fun δ hδ => hδ t)
  have h := ht.deriv_eq
  rw [deriv_continuousTraceApply E (hA.differentiableAt (by norm_num)),
      deriv_continuousTraceApply Complex.ofRealCLM (hf t)] at h
  exact h

/-- The actual Fourier coefficients of the first uniform curvature and
torsion amplitudes are the classical multiples of the physical displacement
coefficients. No regularity of an artificial Fourier truncation is used. -/
theorem circularAxis_uniformAmplitude_modes
    {γ : ℝ → ℝ → Vec3 ℝ} (hRef : γ 0 = circleRadial)
    (hTrace : ∀ t : ℝ, CompactSpatialDerivativeTracesAt 3 γ 0 t)
    (hRegular : ∀ t : ℝ, ∀ᶠ δ in 𝓝 0,
      0 < deriv (γ δ) t ⬝ᵥ deriv (γ δ) t ∧
      0 < deriv (curveAxisTangent (γ δ)) t ⬝ᵥ deriv (curveAxisTangent (γ δ)) t)
    (hPeriod : ∀ᶠ δ in 𝓝 0, Function.Periodic (γ δ) (2 * Real.pi))
    {K J : ℝ → Vacuum.ToroidalTrace} (hK : ContDiffAt ℝ 2 K 0) (hJ : ContDiffAt ℝ 2 J 0)
    (hKactual : ∀ᶠ δ in 𝓝 0, ∀ t : ℝ, K δ (t : AddCircle (2 * Real.pi)) =
      (curveAxisCurvature (γ δ) t : ℂ))
    (hJactual : ∀ᶠ δ in 𝓝 0, ∀ t : ℝ, J δ (t : AddCircle (2 * Real.pi)) =
      (curveAxisTorsion (γ δ) t : ℂ)) (m : ℤ) :
    let η := fun θ => deriv (fun δ => γ δ θ) 0
    let F := fun θ => circularDisplacementComponents η θ 0
    let G := fun θ => circularDisplacementComponents η θ 2
    fourierCoefficientCLM m (uniformParameterAmplitude K 0).linear =
        ((m : ℂ)^2 - 1) * Vacuum.geometricAngularMode m F ∧
      fourierCoefficientCLM m (uniformParameterAmplitude J 0).linear =
        ((m : ℂ)*Complex.I) * (1-(m : ℂ)^2) * Vacuum.geometricAngularMode m G := by
  rw [uniformTrace_variation_mode hK
      (fun t => (curveAxis_curvatureTorsion_firstVariation hRef hTrace hRegular t).1.differentiableAt) hKactual,
    uniformTrace_variation_mode hJ
      (fun t => (curveAxis_curvatureTorsion_firstVariation hRef hTrace hRegular t).2.differentiableAt) hJactual]
  exact curveAxis_curvatureTorsion_mode_of_compactFamily hRef hTrace hRegular hPeriod m

/-- The actual compact Boozer chart over one toroidal period suffices for
identifying the two uniform first-amplitude modes used in the geometric
compatibility equations. -/
theorem diskAxis_uniformAmplitude_modes
    {C : Set (Vec3 ℝ)} [CompactSpace C] {s : Set ℝ} {n : ℕ}
    {X : ℝ → Vec3 ℝ → Vec3 ℝ} (hX : CompactSpatialDerivativeTraces C s n X)
    (hs : IsOpen s) (h₀ : (0 : ℝ) ∈ s) (hn : 3 ≤ n)
    (hRef : diskAxisCurve (X 0) = circleRadial)
    (hC : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), transverseSlice θ 0 ∈ C)
    (hSlice : ∀ δ ∈ s, ∀ θ, ContDiffAt ℝ n (X δ) (transverseSlice θ 0))
    (hPer : ∀ δ ∈ s, ∀ θ,
      (fun z => X δ ((2 * Real.pi) • basisPhi + z)) =ᶠ[𝓝 (transverseSlice θ 0)] X δ)
    (hInv : ∀ δ ∈ s, ∀ θ, (fderiv ℝ (X δ) (transverseSlice θ 0)).IsInvertible)
    (hCurv : ∀ δ ∈ s, ∀ θ,
      0 < deriv (curveAxisTangent (diskAxisCurve (X δ))) θ ⬝ᵥ
        deriv (curveAxisTangent (diskAxisCurve (X δ))) θ)
    {K J : uniformTraceFunctions (X := AddCircle (2 * Real.pi)) 0}
    (hK : ∀ δ ∈ s, ∀ θ : ℝ, K.1 δ (θ : AddCircle (2 * Real.pi)) =
      (curveAxisCurvature (diskAxisCurve (X δ)) θ : ℂ))
    (hJ : ∀ δ ∈ s, ∀ θ : ℝ, J.1 δ (θ : AddCircle (2 * Real.pi)) =
      (curveAxisTorsion (diskAxisCurve (X δ)) θ : ℂ)) (m : ℤ) :
    let η := fun θ => deriv (fun δ => diskAxisCurve (X δ) θ) 0
    let F := fun θ => circularDisplacementComponents η θ 0
    let G := fun θ => circularDisplacementComponents η θ 2
    fourierCoefficientCLM m (uniformParameterAmplitudeHom 0 K).linear =
        ((m : ℂ)^2 - 1) * Vacuum.geometricAngularMode m F ∧
      fourierCoefficientCLM m (uniformParameterAmplitudeHom 0 J).linear =
        ((m : ℂ)*Complex.I) * (1-(m : ℂ)^2) * Vacuum.geometricAngularMode m G := by
  have hNear : ∀ᶠ δ in 𝓝 0, δ ∈ s := hs.mem_nhds h₀
  have hTrace (θ : ℝ) : CompactSpatialDerivativeTracesAt 3
      (fun δ => diskAxisCurve (X δ)) 0 θ :=
    compactDiskAxisTraces_of_periodicFamily (hX.of_le hn) hs h₀ θ hC
      (fun δ hδ θ => (hSlice δ hδ θ).of_le (by exact_mod_cast hn)) hPer
  have hRegular (θ : ℝ) : ∀ᶠ δ in 𝓝 0,
       0 < deriv (diskAxisCurve (X δ)) θ ⬝ᵥ deriv (diskAxisCurve (X δ)) θ ∧
       0 < deriv (curveAxisTangent (diskAxisCurve (X δ))) θ ⬝ᵥ
         deriv (curveAxisTangent (diskAxisCurve (X δ))) θ :=
    hNear.mono (fun δ hδ =>
      ⟨diskAxisCurve_positiveSpeed ((hSlice δ hδ θ).differentiableAt (by exact_mod_cast
        (show n ≠ 0 by omega))) (hInv δ hδ θ),hCurv δ hδ θ⟩)
  have hPeriod : ∀ᶠ δ in 𝓝 0, Function.Periodic (diskAxisCurve (X δ)) (2 * Real.pi) := by
    refine hNear.mono (fun δ hδ θ => ?_)
    have h := (hPer δ hδ θ).eq_of_nhds
    change X δ ((2 * Real.pi) • basisPhi + transverseSlice θ 0) =
      X δ (transverseSlice θ 0) at h
    have he : (2 * Real.pi) • basisPhi + transverseSlice θ 0 =
        transverseSlice (θ + 2 * Real.pi) 0 := by
      simp only [transverseSlice,map_zero,zero_add,add_smul,add_comm (θ • basisPhi)]
    rw [he] at h
    exact h
  exact circularAxis_uniformAmplitude_modes hRef hTrace hRegular hPeriod
    K.property J.property (hNear.mono hK) (hNear.mono hJ) m

/-- At nonrigid integer modes the two physical displacement coefficients are
uniquely detected by the first curvature and torsion coefficients. -/
theorem circularAxis_mode_vanishes_iff {m : ℤ} (hm : 2 ≤ m.natAbs) (F G : ℂ) :
    ((m : ℂ)^2 - 1) * F = 0 ∧ ((m : ℂ)*Complex.I) * (1-(m : ℂ)^2) * G = 0 ↔
      F = 0 ∧ G = 0 := by
  have hi : (m.natAbs : ℤ)^2 = m^2 :=
    Int.natAbs_eq_iff_sq_eq.mp (Int.natAbs_natCast m.natAbs)
  have hm₂ : (1 : ℤ) < m^2 := by
    rw [← hi]
    have h := (show (2 : ℤ) ≤ (m.natAbs : ℤ) by exact_mod_cast hm)
    nlinarith
  have h₁ : (m : ℂ)^2 ≠ 1 := by
    intro h
    have hm₁ : m^2 = 1 := by exact_mod_cast h
    omega
  have hm₀ : m ≠ 0 := by
    intro h
    simp [h] at hm
  have hd : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hm₀) Complex.I_ne_zero
  simp only [mul_eq_zero,sub_eq_zero,h₁,Ne.symm h₁,hd,false_or]

/-- A continuous real angular displacement with all nonrigid modes zero
has precisely a constant plus real first-harmonic components. -/
theorem realAngular_eq_firstHarmonics_of_modes_vanish {f : ℝ → ℝ}
    (hf : Continuous f) (hPeriod : Function.Periodic f (2 * Real.pi))
    (hModes : ∀ (m : ℤ), 2 ≤ m.natAbs → Vacuum.geometricAngularMode m f = 0) :
    ∃ a b c : ℝ, ∀ t, f t = a + b * Real.cos t + c * Real.sin t := by
  obtain ⟨A,hA⟩ := periodic_realTrace hf hPeriod
  let a := fun n => fourierCoeff (A : AddCircle (2 * Real.pi) → ℂ) n
  let S : Finset ℤ := {-1,0,1}
  have hOutside (n : ℤ) (hn : n ∉ S) : a n = 0 := by
    change fourierCoefficientCLM n A = 0
    rw [Vacuum.traceMode_eq_geometricAngularMode n hA]
    apply hModes n
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    omega
  have hExp₁ (t : ℝ) : fourier (T := 2 * Real.pi) 1 (t : AddCircle (2 * Real.pi)) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    simp only [fourier_coe_apply,Int.cast_one,mul_one]
    rw [show
      2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) / (↑(2 * Real.pi) : ℂ) =
        (t : ℂ) * Complex.I by push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring,
      Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  have hExpNeg (t : ℝ) : fourier (T := 2 * Real.pi) (-1) (t : AddCircle (2 * Real.pi)) =
      (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    simp only [fourier_coe_apply,Int.cast_neg,Int.cast_one]
    rw [show
      2 * (Real.pi : ℂ) * Complex.I * (-1) * (t : ℂ) / (↑(2 * Real.pi) : ℂ) =
        (↑(-t) : ℂ) * Complex.I by push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring,
      Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
    simp [sub_eq_add_neg]
  refine ⟨(a 0).re,(a (-1)).re+(a 1).re,(a (-1)).im-(a 1).im,fun t => ?_⟩
  have hRecon := reconstruct_of_fourier_support A S hOutside (t : AddCircle (2 * Real.pi))
  rw [hA] at hRecon
  change (f t : ℂ) = ∑ n ∈ S, a n • fourier n (t : AddCircle (2 * Real.pi)) at hRecon
  have hInsert₁ : (-1 : ℤ) ∉ ({0,1} : Finset ℤ) := by decide
  have hInsert₀ : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  simp only [S,Finset.sum_insert hInsert₁,Finset.sum_insert hInsert₀,Finset.sum_singleton,
    smul_eq_mul,fourier_zero,mul_one,hExp₁,hExpNeg] at hRecon
  have hRe := congrArg Complex.re hRecon
  simp only [Complex.ofReal_re,Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_add,
    Complex.mul_im,Complex.add_im,Complex.sub_im] at hRe
  rw [hRe]
  ring

/-- After all nonrigid angular modes vanish, an axis displacement is an
infinitesimal translation and rotation, a possible axisymmetric radius
variation, and a tangential reparameterization. This keeps the radius
variation explicit. -/
theorem circularDisplacement_rigid_decomposition {η : ℝ → Vec3 ℝ} {n : WithTop ℕ∞}
    (hη : ContDiff ℝ n η) (hPeriod : Function.Periodic η (2 * Real.pi))
    (hModes : ∀ (m : ℤ), 2 ≤ m.natAbs →
      Vacuum.geometricAngularMode m (fun t => circularDisplacementComponents η t 0) = 0 ∧
      Vacuum.geometricAngularMode m (fun t => circularDisplacementComponents η t 2) = 0) :
    ∃ (translation angularVelocity : Vec3 ℝ) (radiusVariation : ℝ) (reparameterization : ℝ → ℝ),
      ContDiff ℝ n reparameterization ∧ Function.Periodic reparameterization (2 * Real.pi) ∧
      ∀ t, η t = translation + angularVelocity ⨯₃ circleRadial t +
        radiusVariation • circleRadial t + reparameterization t • circleTangent t := by
  let F := fun t => circularDisplacementComponents η t 0
  let H := fun t => circularDisplacementComponents η t 1
  let G := fun t => circularDisplacementComponents η t 2
  have hD := contDiff_pi.mp (circularDisplacementComponents_contDiff hη)
  have hP := circularDisplacementComponents_periodic hPeriod
  obtain ⟨f₀,a,b,hF⟩ := realAngular_eq_firstHarmonics_of_modes_vanish
    (hD 0).continuous (fun t => congrFun (hP t) 0) (fun m hm => (hModes m hm).1)
  obtain ⟨g₀,c,d,hG⟩ := realAngular_eq_firstHarmonics_of_modes_vanish
    (hD 2).continuous (fun t => congrFun (hP t) 2) (fun m hm => (hModes m hm).2)
  let ρ := fun t => H t + a * Real.sin t - b * Real.cos t
  refine ⟨![a,b,g₀],![d,-c,0],f₀,ρ,?_,?_,?_⟩
  · exact ((hD 1).add (contDiff_const.mul Real.contDiff_sin)).sub
      (contDiff_const.mul Real.contDiff_cos)
  · intro t
    dsimp [ρ,H]
    rw [congrFun (hP t) 1,Real.sin_add_two_pi,Real.cos_add_two_pi]
  · intro t
    have he : cylindricalVector F H G t = η t :=
      congrFun (cylindricalVector_circularDisplacementComponents η) t
    rw [← he]
    ext i
    fin_cases i <;> simp [cylindricalVector,circleRadial,circleTangent,cross_apply,basisPhi,ρ,F,G,hF,hG,smul_eq_mul]
    · linear_combination a * Real.sin_sq_add_cos_sq t
    · linear_combination b * Real.sin_sq_add_cos_sq t
    · ring

/-- Vanishing nonrigid modes of the actual curvature and torsion first
amplitudes leaves the family displacement rigid up to its radius
variation and a toroidally periodic change of axis parameter. -/
theorem curveAxis_displacement_rigid_decomposition_of_modes
    {γ : ℝ → ℝ → Vec3 ℝ} (hRef : γ 0 = circleRadial)
    (hTrace : ∀ t : ℝ, CompactSpatialDerivativeTracesAt 3 γ 0 t)
    (hRegular : ∀ t : ℝ, ∀ᶠ δ in 𝓝 0,
      0 < deriv (γ δ) t ⬝ᵥ deriv (γ δ) t ∧
      0 < deriv (curveAxisTangent (γ δ)) t ⬝ᵥ deriv (curveAxisTangent (γ δ)) t)
    (hPeriod : ∀ᶠ δ in 𝓝 0, Function.Periodic (γ δ) (2 * Real.pi))
    {K J : ℝ → Vacuum.ToroidalTrace} (hK : ContDiffAt ℝ 2 K 0) (hJ : ContDiffAt ℝ 2 J 0)
    (hKactual : ∀ᶠ δ in 𝓝 0, ∀ t : ℝ, K δ (t : AddCircle (2 * Real.pi)) =
      (curveAxisCurvature (γ δ) t : ℂ))
    (hJactual : ∀ᶠ δ in 𝓝 0, ∀ t : ℝ, J δ (t : AddCircle (2 * Real.pi)) =
      (curveAxisTorsion (γ δ) t : ℂ))
    (hModes : ∀ m : ℤ, 2 ≤ m.natAbs →
      fourierCoefficientCLM m (uniformParameterAmplitude K 0).linear = 0 ∧
      fourierCoefficientCLM m (uniformParameterAmplitude J 0).linear = 0) :
    ∃ (translation angularVelocity : Vec3 ℝ) (radiusVariation : ℝ) (reparameterization : ℝ → ℝ),
      ContDiff ℝ 3 reparameterization ∧ Function.Periodic reparameterization (2 * Real.pi) ∧
      ∀ t, deriv (fun δ => γ δ t) 0 = translation + angularVelocity ⨯₃ circleRadial t +
        radiusVariation • circleRadial t + reparameterization t • circleTangent t := by
  have hη : ContDiff ℝ 3 (fun t => deriv (fun δ => γ δ t) 0) :=
    contDiff_iff_contDiffAt.mpr (fun t => (hTrace t).contDiffAt_parameterVariation)
  apply circularDisplacement_rigid_decomposition hη (parameterVariation_periodic hPeriod)
  intro m hm
  have h := circularAxis_uniformAmplitude_modes hRef hTrace hRegular hPeriod hK hJ hKactual hJactual m
  dsimp only at h
  apply (circularAxis_mode_vanishes_iff hm _ _).mp
  exact ⟨h.1.symm.trans (hModes m hm).1,h.2.symm.trans (hModes m hm).2⟩

end
end GarrenBoozer.Geometry
