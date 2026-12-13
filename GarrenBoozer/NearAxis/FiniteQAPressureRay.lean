import GarrenBoozer.NearAxis.PhysicalWeakPressureVariation
import GarrenBoozer.NearAxis.DiskTaylorInjective

/-! A uniformly negligible strength defect leaves the weak magnetic-pressure
coefficients unchanged. All angular estimates use the sup norm. -/

namespace GarrenBoozer.NearAxis

open Geometry Asymptotics Filter AddCircle MeasureTheory MvPolynomial Set
open scoped Topology BigOperators Nat

noncomputable section

/-- A pointwise estimate uniform in the angle is a sup-norm estimate
for the continuous angular trace. -/
theorem trace_isLittleO_of_uniform_bound
    {X V : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup V]
    {l : Filter ℝ} {error : ℝ → C(X,V)} {e scale : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (he : e =o[l] scale)
    (hBound : ∀ᶠ r in l, ∀ θ, ‖error r θ‖ ≤ M*‖e r‖) :
    error =o[l] scale := by
  apply (IsBigO.of_bound M ?_).trans_isLittleO he
  exact hBound.mono fun r hr => (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg _))).2 hr

/-- The weak pressure row keeps its coefficients if its pointwise
residual differs from zero by a uniform `o(r²)` angular trace. -/
theorem weakPressureRay_coefficients_of_small_error {T : ℝ} [Fact (0 < T)]
    {β : Transverse → C(AddCircle T, ℂ)} {p : Transverse → ℝ}
    {βφ : ℝ → AddCircle T → ℂ} {source error : ℝ → C(AddCircle T, ℂ)}
    {s : ℕ → C(AddCircle T, ℂ)} (m : ℤ) (w : Transverse) (hw : w ≠ 0) (ω ω₂ : ℝ)
    (hβ : ContDiffAt ℝ 2 β 0)
    (hPitch : DiskPeano 2 p (MvPolynomial.C ω + MvPolynomial.C ω₂*radiusSquaredPolynomial))
    (hSource : (fun r => source r - ∑ k ∈ Finset.range 3, r^k • s k)
      =o[𝓝[>] (0 : ℝ)] (fun r => r^2))
    (hError : error =o[𝓝[>] (0 : ℝ)] (fun r => r^2))
    (hWeak : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), WeakToroidalDerivative (β (r • w)) (βφ r))
    (hInt : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Integrable (βφ r) haarAddCircle)
    (hRaw : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ θ : AddCircle T,
      βφ r θ + (p (r • w) • fderiv ℝ β (r • w) (poloidalGenerator (r • w))) θ
        + source r θ = error r θ) :
    let d : ℂ := 2*Real.pi*Complex.I*m/T
    let b : ℝ → C(AddCircle T, ℂ) := fun r => β (r • w)
    ∀ k ≤ 2, d * fourierCoeff (((k ! : ℝ)⁻¹ • iteratedDeriv k b 0 : C(AddCircle T, ℂ)) :
          AddCircle T → ℂ) m +
        fourierCoeff ((pitchPoloidalCoefficients β w ω k + s k : C(AddCircle T, ℂ)) :
          AddCircle T → ℂ) m = 0 := by
  apply weakPressureRay_coefficients (source := fun r => source r - error r)
    m w hw ω ω₂ hβ hPitch ?_ hWeak hInt ?_
  · exact (hSource.sub hError).congr_left fun r => by abel
  · filter_upwards [hRaw] with r hr θ
    simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply]
    linear_combination hr θ

/-- Equal zeroth, first and second radial derivatives of two traces
give a quadratic Peano error in the trace norm. -/
theorem trace_isLittleO_of_equal_quadratic_Taylor
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ℝ → V}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hEqual : ∀ k ≤ 2, iteratedDeriv k f 0 = iteratedDeriv k g 0) :
    (fun r => f r-g r) =o[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
  have h := (radialTaylor_littleO_of_contDiffAt hf).sub (radialTaylor_littleO_of_contDiffAt hg)
  refine h.congr_left fun r => ?_
  have hSum : (∑ k ∈ Finset.range 3, r^k • ((k ! : ℝ)⁻¹ • iteratedDeriv k f 0)) =
      ∑ k ∈ Finset.range 3, r^k • ((k ! : ℝ)⁻¹ • iteratedDeriv k g 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hEqual k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [hSum]
  abel

/-- Actual transverse Taylor quasi-axisymmetry through order two gives
uniform quadratic smallness along every radial ray of the actual strength. -/
theorem strengthRay_isLittleO_of_constant_diskTaylor {T : ℝ} [Fact (0 < T)]
    {A : Transverse → C(AddCircle T,ℝ)} {b : ℝ → Transverse → ℝ} (w : Transverse)
    (hA : ContDiffAt ℝ 2 A 0) (hb : ∀ t, ContDiffAt ℝ 2 (b t) 0)
    (hEval : ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ, A u (t : AddCircle T) = b t u)
    (hQA : ∀ t, diskTaylor (b t) 2 = diskTaylor (b 0) 2) :
    (fun r : ℝ => A (r • w) - ContinuousMap.const (AddCircle T) (b 0 (r • w)))
      =o[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
  let C₀ : ℝ →L[ℝ] C(AddCircle T,ℝ) := ContinuousLinearMap.const ℝ (AddCircle T)
  let L : ℝ →L[ℝ] Transverse := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hRef : ContDiffAt ℝ 2 (C₀ ∘ b 0) 0 := C₀.contDiff.contDiffAt.comp 0 (hb 0)
  have hARay : ContDiffAt ℝ 2 (fun r : ℝ => A (r • w)) 0 := by
    have h : ContDiffAt ℝ 2 A (L 0) := by simpa using hA
    exact h.comp 0 L.contDiff.contDiffAt
  have hRefRay : ContDiffAt ℝ 2 (fun r : ℝ => ContinuousMap.const (AddCircle T) (b 0 (r • w))) 0 := by
    have h : ContDiffAt ℝ 2 (C₀ ∘ b 0) (L 0) := by simpa using hRef
    exact h.comp 0 L.contDiff.contDiffAt
  apply trace_isLittleO_of_equal_quadratic_Taylor hARay hRefRay
  intro k hk
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  change iteratedDeriv k (fun r : ℝ => A (r • w)) 0 =
    iteratedDeriv k (fun r : ℝ => (C₀ ∘ b 0) (r • w)) 0
  rw [iteratedDeriv_diskRay A w k (hA.of_le hk'),
    iteratedDeriv_diskRay (C₀ ∘ b 0) w k (hRef.of_le hk'),
    C₀.iteratedFDeriv_comp_left (hb 0) hk']
  apply ContinuousMap.ext
  intro θ
  obtain ⟨t,rfl⟩ := Quotient.exists_rep θ
  let E : C(AddCircle T,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (t : AddCircle T)
  have he : E ∘ A =ᶠ[𝓝 (0 : Transverse)] b t := hEval.mono fun _ h => h t
  have hD := (he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
  rw [E.iteratedFDeriv_comp_left hA hk',diskTaylor_iteratedFDeriv_eq (hb t) (hb 0) (hQA t) hk] at hD
  exact congrArg (fun Z : Transverse [×k]→L[ℝ] ℝ => Z (fun _ => w)) hD

/-- The existing compact angular construction for a real scalar gives
the continuous real strength trace used by the inverse-square estimate. -/
theorem pressureStrengthTrace_of_local_C2 {T : ℝ} [Fact (0 < T)] {V : Set Transverse}
    {b : Vec3 ℝ → ℝ} (hV : IsOpen V)
    (hb : ∀ u ∈ V, ∀ t, ContDiffAt ℝ 2 b (transverseSlice t u))
    (hPer : ∀ u ∈ V, Function.Periodic (fun t => b (transverseSlice t u)) T) :
    ∃ A : Transverse → C(AddCircle T,ℝ), ContDiffOn ℝ 2 A V ∧
      ∀ u ∈ V, ∀ t : ℝ, A u (t : AddCircle T) = b (transverseSlice t u) := by
  obtain ⟨A,_,hA,hEval,_⟩ := betaDiskTraces_of_local_C2 hV hb hPer
  let L : C(AddCircle T,ℂ) →L[ℝ] C(AddCircle T,ℝ) := compactTracePostcompose Complex.reCLM
  refine ⟨L ∘ A,L.contDiff.contDiffOn.comp hA (mapsTo_univ _ _),fun u hu t => ?_⟩
  change (A u (t : AddCircle T)).re = _
  rw [hEval u hu t,Complex.ofReal_re]

private theorem reciprocalSquare_gap_bound {x y c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hx : c ≤ ‖x‖) (hy : c ≤ ‖y‖) (hxM : ‖x‖ ≤ M) (hyM : ‖y‖ ≤ M) :
    ‖(x^2)⁻¹-(y^2)⁻¹‖ ≤ (2*M/c^4)*‖x-y‖ := by
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (hc.trans_le hx)
  have hy₀ : y ≠ 0 := norm_pos_iff.mp (hc.trans_le hy)
  have he : (x^2)⁻¹-(y^2)⁻¹ = (y-x)*(y+x)/(x^2*y^2) := by
    field_simp [hx₀,hy₀]
    ring
  have hSum : ‖y+x‖ ≤ 2*M := (norm_add_le _ _).trans (by linarith)
  have hDen : c^4 ≤ ‖x^2‖*‖y^2‖ := by
    rw [show c^4 = c^2*c^2 by ring,norm_pow,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ hc.le hx 2) (pow_le_pow_left₀ hc.le hy 2)
      (by positivity) (by positivity)
  calc
    _ = ‖x-y‖*‖y+x‖/(‖x^2‖*‖y^2‖) := by rw [he,norm_div,norm_mul,norm_mul,norm_sub_rev y x]
    _ ≤ ‖x-y‖*(2*M)/c^4 := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hSum (norm_nonneg _)) (by positivity) hDen
    _ = (2*M/c^4)*‖x-y‖ := by ring

/-- The difference of the two `1/b²` terms in the magnetic pressure row,
made continuous everywhere by clipping the squared angular strength below a
fixed positive threshold. On physical rays with `c ≤ ‖b‖` the clipping is inactive. -/
def pressureStrengthErrorTrace {X : Type*} [TopologicalSpace X] {c : ℝ}
    (hc : 0 < c) (b : C(X,ℝ)) (strength coefficient : ℝ) : C(X,ℂ) := by
  refine ⟨fun θ => (coefficient*((max (c^2) ((b θ)^2))⁻¹-(strength^2)⁻¹) : ℝ),?_⟩
  have hMax : Continuous (fun θ : X => max (c^2) ((b θ)^2)) :=
    continuous_const.max (b.continuous.pow 2)
  have hInv : Continuous (fun θ : X => (max (c^2) ((b θ)^2))⁻¹) :=
    hMax.inv₀ fun θ => ne_of_gt ((sq_pos_of_pos hc).trans_le (le_max_left _ _))
  have hDiff : Continuous (fun θ : X => (max (c^2) ((b θ)^2))⁻¹-(strength^2)⁻¹) :=
    hInv.sub continuous_const
  have hProd : Continuous (fun θ : X => coefficient*((max (c^2) ((b θ)^2))⁻¹-(strength^2)⁻¹)) :=
    continuous_const.mul hDiff
  exact Complex.continuous_ofReal.comp hProd

theorem pressureStrengthErrorTrace_apply {X : Type*} [TopologicalSpace X] {c : ℝ}
    (hc : 0 < c) (b : C(X,ℝ)) (strength coefficient : ℝ) (θ : X) (hb : c ≤ ‖b θ‖) :
    pressureStrengthErrorTrace hc b strength coefficient θ =
      (coefficient*(((b θ)^2)⁻¹-(strength^2)⁻¹) : ℝ) := by
  have hb₂ : c^2 ≤ (b θ)^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ hc.le hb 2
  change (↑(coefficient*((max (c^2) ((b θ)^2))⁻¹-(strength^2)⁻¹)) : ℂ) = _
  rw [max_eq_right hb₂]

/-- A uniformly quadratic-small angular deviation of the true field
strength from its reference section gives a quadratic-small pressure source
error, at any nonvanishing bounded strength with bounded flux coefficient. -/
theorem pressureStrengthErrorTrace_isLittleO
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {b : ℝ → C(X,ℝ)} {strength coefficient scale : ℝ → ℝ} {l : Filter ℝ} {c M A : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hB : ∀ᶠ r in l, c ≤ ‖strength r‖ ∧ ‖strength r‖ ≤ M ∧ ‖coefficient r‖ ≤ A ∧
      ∀ θ, c ≤ ‖b r θ‖ ∧ ‖b r θ‖ ≤ M)
    (hSmall : (fun r => b r - ContinuousMap.const X (strength r)) =o[l] scale) :
    (fun r => pressureStrengthErrorTrace hc (b r) (strength r) (coefficient r)) =o[l] scale := by
  have hNorm : (fun r => ‖b r - ContinuousMap.const X (strength r)‖) =o[l] scale := hSmall.norm_left
  apply trace_isLittleO_of_uniform_bound (M := A*(2*M/c^4)) (by positivity) hNorm
  filter_upwards [hB] with r ⟨hs,hsM,hC,hBs⟩ θ
  obtain ⟨hb,hbM⟩ := hBs θ
  rw [pressureStrengthErrorTrace_apply hc _ _ _ _ hb,Complex.norm_real,norm_mul]
  have hOp := reciprocalSquare_gap_bound hc hM hb hs hbM hsM
  have hDiff : ‖b r θ-strength r‖ ≤ ‖b r - ContinuousMap.const X (strength r)‖ := by
    simpa only [ContinuousMap.sub_apply,ContinuousMap.const_apply] using
      ContinuousMap.norm_coe_le_norm (b r - ContinuousMap.const X (strength r)) θ
  calc
    _ ≤ A*((2*M/c^4)*‖b r θ-strength r‖) := mul_le_mul hC hOp (norm_nonneg _) hA
    _ ≤ A*(2*M/c^4)*‖‖b r - ContinuousMap.const X (strength r)‖‖ := by
      rw [Real.norm_of_nonneg (norm_nonneg _),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDiff (by positivity)) hA

private theorem boozerPressureRay_data_with_error {T : ℝ} [Fact (0 < T)]
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N : ℝ} {strength : Transverse → ℝ}
    {βTrace βthetaTrace : Transverse → C(AddCircle T, ℂ)}
    {error : ℝ → C(AddCircle T, ℂ)}
    (w : Transverse)
    (hβ : ContDiffAt ℝ 2 βTrace 0)
    (hTrace : ∀ᶠ y : Transverse in 𝓝 (0 : Transverse), ∀ theta : ℝ,
      βTrace y (theta : AddCircle T) = (β (transverseSlice theta y) : ℂ))
    (htheta : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      βthetaTrace (r • w) (theta : AddCircle T) = (fderiv ℝ β (transverseSlice theta (r • w)) basisPhi : ℂ))
    (hTube : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice theta (r • w)) B₀ N)
    (hError : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      error r (theta : AddCircle T) =
        ((magneticPressureSource B₀ ι I G P strength (r • w) -
          magneticPressureSource B₀ ι I G P (b ∘ transverseSlice theta) (r • w) : ℝ) : ℂ)) :
    (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), WeakToroidalDerivative (βTrace (r • w)) (βthetaTrace (r • w))) ∧
    (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : AddCircle T,
      let y := r • w
      βthetaTrace y theta + ((ι (B₀*diskRadiusSquared y/2)-N) •
        fderiv ℝ βTrace y (poloidalGenerator y)) theta +
        (magneticPressureSource B₀ ι I G P strength y : ℂ) = error r theta) := by
  have hRay : Tendsto (fun r : ℝ => r • w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun r : ℝ => r • w) (Set.Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    simpa only [zero_smul] using hc.tendsto
  constructor
  · filter_upwards [htheta, hTube, hRay.eventually hTrace] with r hthetar hr hTraceR
    apply Vacuum.weakToroidalDerivative_of_hasDerivAt
    intro theta
    obtain ⟨χ, ρ, hEq⟩ := hr theta
    let y := r • w
    have hline : HasDerivAt (fun t : ℝ => transverseSlice t y) basisPhi theta := by
      simpa only [transverseSlice, id_eq, one_smul] using
        ((hasDerivAt_id theta).smul_const basisPhi).const_add (transverseInclusion y)
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt theta
      (hEq.betaDifferentiable.hasFDerivAt.comp_hasDerivAt theta hline)
    have he : (fun t : ℝ => βTrace y (t : AddCircle T)) =
        Complex.ofRealCLM ∘ β ∘ fun t : ℝ => transverseSlice t y := funext hTraceR
    rw [he, hthetar]
    exact h
  · have hNear : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 βTrace (r • w) := by
      exact hRay.eventually (hβ.eventually (by norm_num))
    filter_upwards [htheta, hTube, hNear, hRay.eventually hTrace.eventually_nhds,hError]
      with r hthetar hr hs hTraceNear hErrorR
    intro θ
    obtain ⟨theta, rfl⟩ := Quotient.exists_rep θ
    obtain ⟨χ, ρ, hEq⟩ := hr theta
    let e : C(AddCircle T, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ (theta : AddCircle T)
    let y := r • w
    have hβD : DifferentiableAt ℝ βTrace y := hs.differentiableAt (by norm_num)
    have hg := (e.hasFDerivAt.comp y hβD.hasFDerivAt).fderiv
    have hsli : HasFDerivAt (transverseSlice theta) transverseInclusion y :=
      transverseInclusion.hasFDerivAt.add_const _
    have hbD := (hEq.betaDifferentiable.hasFDerivAt.comp y hsli)
    have hh := (Complex.ofRealCLM.hasFDerivAt.comp y hbD).fderiv
    have heq : e ∘ βTrace =ᶠ[𝓝 y] Complex.ofRealCLM ∘ (β ∘ transverseSlice theta) :=
      hTraceNear.mono (fun _ h => h theta)
    rw [heq.fderiv_eq, hh] at hg
    have hAng : (fderiv ℝ (β ∘ transverseSlice theta) y (poloidalGenerator y) : ℂ) =
        (fderiv ℝ βTrace y (poloidalGenerator y)) (theta : AddCircle T) := by
      rw [hbD.fderiv]
      exact congrArg (fun f : Transverse →L[ℝ] ℂ => f (poloidalGenerator y)) hg
    have hval := congrArg (fun t : ℝ => (t : ℂ)) (magneticPressureRow_split_of_equilibrium (strength := b ∘ transverseSlice theta) hEq rfl)
    change βthetaTrace (r • w) (theta : AddCircle T) +
      ((ι (B₀*diskRadiusSquared y/2)-N) • fderiv ℝ βTrace y (poloidalGenerator y))
        (theta : AddCircle T) + (magneticPressureSource B₀ ι I G P strength y : ℂ) =
        error r (theta : AddCircle T)
    rw [hthetar,hErrorR]
    simp only [ContinuousMap.smul_apply,Complex.real_smul]
    rw [← hAng]
    push_cast at hval ⊢
    dsimp only [y]
    linear_combination hval

/-- The scalar flux coefficient multiplying the strength inverse square in
the magnetic pressure source. -/
def pressureStrengthCoefficient (B₀ : ℝ) (ι I G P : ℝ → ℝ) (w : Transverse) : ℝ :=
  let ψ := B₀ * diskRadiusSquared w / 2
  deriv P ψ * (G ψ + ι ψ * I ψ)

private theorem rayPeano_tendsto_at_zero {f : Transverse → ℝ} {p : DiskPolynomial ℝ}
    (h : DiskPeano 2 f p) {w : Transverse} (hw : w ≠ 0) :
    Tendsto (fun r : ℝ => f (r • w)) (𝓝[>] 0) (𝓝 (eval 0 p)) := by
  have hPower : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have hCont : ContinuousAt (fun r : ℝ => r^2) 0 := by fun_prop
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hCont.tendsto.mono_left nhdsWithin_le_nhds
  have hPoly : Tendsto (fun r : ℝ => eval (r • w) p) (𝓝[>] 0) (𝓝 (eval 0 p)) := by
    simpa only [zero_smul] using
      ((continuous_eval_diskRay p w).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa only [sub_add_cancel,zero_add] using ((h.2 w hw).trans_tendsto hPower).add hPoly

/-- The actual one-sided flux profile regularity bounds the pressure
source multiplier on every nonzero ray near the magnetic axis. -/
theorem pressureStrengthCoefficient_bounded {B₀ a : ℝ} {ι I G P : ℝ → ℝ}
    (hB₀ : 0 < B₀) (ha : 0 < a) {w : Transverse} (hw : w ≠ 0)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2))) (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (B₀*a/2))) :
    ∃ A ≥ 0, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ‖pressureStrengthCoefficient B₀ ι I G P (r • w)‖ ≤ A := by
  have hp := rayPeano_tendsto_at_zero (diskPeano_fluxProfileDerivative hB₀ ha hP) hw
  have hi := rayPeano_tendsto_at_zero (diskPeano_firstOrderFluxProfile ha
    (contDiffOn_scaledFlux hB₀ hι)) hw
  have hI' := rayPeano_tendsto_at_zero (diskPeano_firstOrderFluxProfile ha
    (contDiffOn_scaledFlux hB₀ (hI.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))) hw
  have hG' := rayPeano_tendsto_at_zero (diskPeano_firstOrderFluxProfile ha
    (contDiffOn_scaledFlux hB₀ (hG.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))) hw
  let f := pressureStrengthCoefficient B₀ ι I G P
  obtain ⟨q,hq⟩ : ∃ q : ℝ, Tendsto (fun r : ℝ => f (r • w)) (𝓝[>] 0) (𝓝 q) :=
    ⟨_, hp.mul (hG'.add (hi.mul hI'))⟩
  refine ⟨‖q‖+1,by positivity,(hq.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono ?_⟩
  intro r hr
  exact hr.le

/-- The strength discrepancy gives uniform upper and lower bounds on
the angular trace when the reference strength tends to a nonzero value. -/
theorem strength_uniform_bounds_of_small_error
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {b : ℝ → C(X,ℝ)} {strength : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hStrength : Tendsto strength (𝓝[>] 0) (𝓝 a))
    (hSmall : (fun r => b r - ContinuousMap.const X (strength r)) =o[𝓝[>] (0 : ℝ)] (fun r => r^2)) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), c ≤ ‖strength r‖ ∧ ‖strength r‖ ≤ M ∧
        ∀ θ, c ≤ ‖b r θ‖ ∧ ‖b r θ‖ ≤ M := by
  let ε := ‖a‖/4
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr ha) (by norm_num)
  have hPower : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have hCont : ContinuousAt (fun r : ℝ => r^2) 0 := by fun_prop
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hCont.tendsto.mono_left nhdsWithin_le_nhds
  have hRef : ∀ᶠ r in 𝓝[>] 0, ‖strength r-a‖ < ε := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hStrength.eventually (Metric.ball_mem_nhds a hε)
  have hTrace : ∀ᶠ r in 𝓝[>] 0, ‖b r - ContinuousMap.const X (strength r)‖ < ε := by
    exact (hSmall.trans_tendsto hPower).norm.eventually (Iio_mem_nhds (by simpa only [norm_zero] using hε))
  refine ⟨2*ε,6*ε,by positivity,by positivity,?_⟩
  filter_upwards [hRef,hTrace] with r hr hTraceR
  have hBnd (x : ℝ) (hx : ‖x-a‖ ≤ 2*ε) : 2*ε ≤ ‖x‖ ∧ ‖x‖ ≤ 6*ε := by
    have hl : ‖a‖ ≤ ‖x-a‖+‖x‖ := by
      have h := norm_add_le (a-x) x
      rwa [sub_add_cancel,norm_sub_rev a x] at h
    have hu : ‖x‖ ≤ ‖x-a‖+‖a‖ := by
      convert norm_add_le (x-a) a using 1
      rw [sub_add_cancel]
    dsimp only [ε] at *
    exact ⟨by linarith,by linarith⟩
  have hRefBound := hBnd (strength r) (by linarith)
  refine ⟨hRefBound.1,hRefBound.2,fun θ => hBnd (b r θ) ?_⟩
  have hNorm : ‖b r θ-strength r‖ ≤ ‖b r - ContinuousMap.const X (strength r)‖ := by
    simpa only [ContinuousMap.sub_apply,ContinuousMap.const_apply] using
      ContinuousMap.norm_coe_le_norm (b r - ContinuousMap.const X (strength r)) θ
  have hTri := norm_add_le (b r θ-strength r) (strength r-a)
  rw [show b r θ-strength r+(strength r-a) = b r θ-a by ring] at hTri
  linarith

private theorem constant_pressure_ray_peano {T : ℝ} [Fact (0 < T)]
    {f : Transverse → ℝ} {p : DiskPolynomial ℝ} {w : Transverse} (hw : w ≠ 0)
    (h : PeanoJet 2 f p) :
    (fun r : ℝ => ContinuousMap.const (AddCircle T) (f (r • w) : ℂ) -
      ∑ k ∈ Finset.range 3, r^k • ContinuousMap.const (AddCircle T) (eval w (homogeneousComponent k p) : ℂ))
      =o[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
  let L : ℝ →L[ℝ] C(AddCircle T, ℂ) :=
    (ContinuousLinearMap.const ℝ (AddCircle T)).comp Complex.ofRealCLM
  have hp : DiskPeano 2 f (truncate 2 p) := h
  have he (r : ℝ) : eval (r • w) (truncate 2 p) =
      ∑ k ∈ Finset.range 3, r^k • eval w (homogeneousComponent k p) := by
    rw [truncate, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact (homogeneousComponent_isHomogeneous k p).eval_smul r w
  have hr := (hp.2 w hw).congr_left (fun r => by rw [he])
  exact radialTaylor_apply_continuousLinearMap L hr

/-- The actual weak magnetic pressure equation gives the same quadratic
source coefficients as the reference section when the true strength trace
agrees to quadratic order in the angular sup norm. -/
theorem boozerPressureRay_allModes_of_quadratic_strength {T : ℝ} [Fact (0 < T)]
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N c M A : ℝ} {strength : Transverse → ℝ}
    {βTrace βthetaTrace : Transverse → C(AddCircle T, ℂ)} {s : DiskPolynomial ℝ}
    {bTrace : ℝ → C(AddCircle T, ℝ)}
    (m : ℤ) (w : Transverse) (hw : w ≠ 0) (ω ω₂ : ℝ)
    (hc : 0 < c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hβ : ContDiffAt ℝ 2 βTrace 0)
    (hTrace : ∀ᶠ y : Transverse in 𝓝 (0 : Transverse), ∀ theta : ℝ,
      βTrace y (theta : AddCircle T) = (β (transverseSlice theta y) : ℂ))
    (htheta : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      βthetaTrace (r • w) (theta : AddCircle T) = (fderiv ℝ β (transverseSlice theta (r • w)) basisPhi : ℂ))
    (hPitch : DiskPeano 2 (fun y => ι (B₀*diskRadiusSquared y/2) - N)
      (MvPolynomial.C ω + MvPolynomial.C ω₂*radiusSquaredPolynomial))
    (hSource : PeanoJet 2 (magneticPressureSource B₀ ι I G P strength) s)
    (hTube : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice theta (r • w)) B₀ N)
    (hStrengthTrace : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      bTrace r (theta : AddCircle T) = b (transverseSlice theta (r • w)))
    (hBound : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), c ≤ ‖strength (r • w)‖ ∧ ‖strength (r • w)‖ ≤ M ∧
      ‖pressureStrengthCoefficient B₀ ι I G P (r • w)‖ ≤ A ∧
      ∀ θ, c ≤ ‖bTrace r θ‖ ∧ ‖bTrace r θ‖ ≤ M)
    (hSmall : (fun r : ℝ => bTrace r - ContinuousMap.const _ (strength (r • w)))
      =o[𝓝[>] (0 : ℝ)] (fun r => r^2)) :
    let d : ℂ := 2*Real.pi*Complex.I*m/T
    let ray : ℝ → C(AddCircle T, ℂ) := fun r => βTrace (r • w)
    ∀ k ≤ 2, d * fourierCoeff (((k ! : ℝ)⁻¹ • iteratedDeriv k ray 0 : C(AddCircle T, ℂ)) :
        AddCircle T → ℂ) m +
      fourierCoeff ((pitchPoloidalCoefficients βTrace w ω k +
        ContinuousMap.const (AddCircle T) (eval w (homogeneousComponent k s) : ℂ) :
          C(AddCircle T, ℂ)) : AddCircle T → ℂ) m = 0 := by
  let error (r : ℝ) := pressureStrengthErrorTrace hc (bTrace r) (strength (r • w))
    (pressureStrengthCoefficient B₀ ι I G P (r • w))
  have he : error =o[𝓝[>] (0 : ℝ)] (fun r : ℝ => r^2) :=
    pressureStrengthErrorTrace_isLittleO hc hM hA hBound hSmall
  have hError : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      error r (θ : AddCircle T) =
        ((magneticPressureSource B₀ ι I G P strength (r • w) -
          magneticPressureSource B₀ ι I G P (b ∘ transverseSlice θ) (r • w) : ℝ) : ℂ) := by
    filter_upwards [hStrengthTrace,hBound] with r hr hb θ
    change pressureStrengthErrorTrace hc (bTrace r) (strength (r • w))
      (pressureStrengthCoefficient B₀ ι I G P (r • w)) (θ : AddCircle T) = _
    rw [pressureStrengthErrorTrace_apply hc _ _ _ _ (hb.2.2.2 _).1,hr θ]
    congr 1
    simp only [magneticPressureSource,pressureStrengthCoefficient,Function.comp_apply,div_eq_mul_inv]
    ring
  obtain ⟨hWeak,hRaw⟩ := boozerPressureRay_data_with_error w hβ hTrace htheta hTube hError
  have hInt : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      Integrable (βthetaTrace (r • w) : AddCircle T → ℂ) haarAddCircle :=
    Eventually.of_forall (fun r => (βthetaTrace (r • w)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  refine weakPressureRay_coefficients_of_small_error (error := error) m w hw ω ω₂ hβ hPitch
    (constant_pressure_ray_peano hw hSource) he hWeak hInt ?_
  filter_upwards [hRaw] with r hr θ
  simpa only [ContinuousMap.const_apply,add_assoc] using hr θ

/-- The physical pressure row with an actual strength Taylor polynomial
that is toroidally constant through degree two. The nonvanishing and
boundedness needed in the inverse-square comparison follow from the axis
strength and the one-sided flux profile assumptions. -/
theorem boozerPressureRay_allModes_of_quadratic_qa {T : ℝ} [Fact (0 < T)]
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N a : ℝ}
    {βTrace βthetaTrace : Transverse → C(AddCircle T, ℂ)} {s : DiskPolynomial ℝ}
    {bTrace : Transverse → C(AddCircle T, ℝ)}
    (m : ℤ) (w : Transverse) (hw : w ≠ 0) (ω ω₂ : ℝ) (hB₀ : 0 < B₀) (ha : 0 < a)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2))) (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (B₀*a/2)))
    (hβ : ContDiffAt ℝ 2 βTrace 0)
    (hTrace : ∀ᶠ y : Transverse in 𝓝 (0 : Transverse), ∀ theta : ℝ,
      βTrace y (theta : AddCircle T) = (β (transverseSlice theta y) : ℂ))
    (htheta : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      βthetaTrace (r • w) (theta : AddCircle T) = (fderiv ℝ β (transverseSlice theta (r • w)) basisPhi : ℂ))
    (hPitch : DiskPeano 2 (fun y => ι (B₀*diskRadiusSquared y/2) - N)
      (C ω + C ω₂*radiusSquaredPolynomial))
    (hSource : PeanoJet 2 (magneticPressureSource B₀ ι I G P (b ∘ transverseSlice 0)) s)
    (hTube : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice theta (r • w)) B₀ N)
    (hbTrace : ContDiffAt ℝ 2 bTrace 0)
    (hb : ∀ t : ℝ, ContDiffAt ℝ 2 (b ∘ transverseSlice t) 0)
    (hEval : ∀ᶠ y : Transverse in 𝓝 0, ∀ t : ℝ, bTrace y (t : AddCircle T) = b (transverseSlice t y))
    (hb₀ : b (transverseSlice 0 0) ≠ 0)
    (hQA : ∀ t : ℝ, diskTaylor (b ∘ transverseSlice t) 2 = diskTaylor (b ∘ transverseSlice 0) 2) :
    let d : ℂ := 2*Real.pi*Complex.I*m/T
    let ray : ℝ → C(AddCircle T, ℂ) := fun r => βTrace (r • w)
    ∀ k ≤ 2, d * fourierCoeff (((k ! : ℝ)⁻¹ • iteratedDeriv k ray 0 : C(AddCircle T, ℂ)) :
        AddCircle T → ℂ) m +
      fourierCoeff ((pitchPoloidalCoefficients βTrace w ω k +
        ContinuousMap.const (AddCircle T) (eval w (homogeneousComponent k s) : ℂ) :
          C(AddCircle T, ℂ)) : AddCircle T → ℂ) m = 0 := by
  have hRay : Tendsto (fun r : ℝ => r • w) (𝓝[>] 0) (𝓝 0) := by
    have hCont : ContinuousAt (fun r : ℝ => r • w) 0 := by fun_prop
    simpa only [zero_smul] using hCont.tendsto.mono_left nhdsWithin_le_nhds
  have hSmall := strengthRay_isLittleO_of_constant_diskTaylor w hbTrace hb hEval hQA
  have hReference := (hb 0).continuousAt.tendsto.comp hRay
  obtain ⟨c,M,hc,hM,hRange⟩ := strength_uniform_bounds_of_small_error hb₀ hReference hSmall
  obtain ⟨A,hA,hCoefficient⟩ := pressureStrengthCoefficient_bounded hB₀ ha hw hι hI hG hP
  refine boozerPressureRay_allModes_of_quadratic_strength m w hw ω ω₂ hc hM hA
    hβ hTrace htheta hPitch hSource hTube (hRay.eventually hEval) ?_ hSmall
  filter_upwards [hRange,hCoefficient] with r hR hC
  exact ⟨hR.1,hR.2.1,hC,hR.2.2⟩

/-- The first two parameter variations of the actual weak pressure row
under finite, quadratic Taylor QA of the strength. The coefficient traces
are the same as those in `actualWeakPressureRay_parameterVariations`. -/
theorem actualWeakPressureRay_parameterVariations_of_quadratic_qa
    {T : ℝ} [Fact (0 < T)] {δ₀ : ℝ}
    {B chart : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ : ℝ → ℝ} {N : ℝ}
    {a : ℝ} (ha : 0 < a)
    {bTrace : ℝ → Transverse → C(AddCircle T,ℝ)}
    {βTrace βthetaTrace : ℝ → Transverse → C(AddCircle T,ℂ)}
    {sourceJet : ℝ → DiskPolynomial ℝ} {ω ω₂ : ℝ → ℝ}
    (m : ℤ) (w : Transverse) (hw : w ≠ 0)
    (βCoeff restCoeff : ℕ → ℝ → C(AddCircle T,ℂ))
    (hReg : ∀ k ≤ 2, ContDiffAt ℝ 2 (βCoeff k) δ₀ ∧ ContDiffAt ℝ 2 (restCoeff k) δ₀)
    (hActual : ∀ᶠ δ in 𝓝 δ₀, ∀ k ≤ 2,
      βCoeff k δ = (k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => βTrace δ (r • w)) 0 ∧
      restCoeff k δ = pitchPoloidalCoefficients (βTrace δ) w (ω δ) k +
        ContinuousMap.const (AddCircle T) (eval w (homogeneousComponent k (sourceJet δ)) : ℂ))
    (hβ : ∀ᶠ δ in 𝓝 δ₀, ContDiffAt ℝ 2 (βTrace δ) 0)
    (hTrace : ∀ᶠ δ in 𝓝 δ₀, ∀ᶠ y : Transverse in 𝓝 (0 : Transverse), ∀ t : ℝ,
      βTrace δ y (t : AddCircle T) = (β δ (transverseSlice t y) : ℂ))
    (hTheta : ∀ᶠ δ in 𝓝 δ₀, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      βthetaTrace δ (r • w) (t : AddCircle T) =
        (fderiv ℝ (β δ) (transverseSlice t (r • w)) basisPhi : ℂ))
    (hPitch : ∀ᶠ δ in 𝓝 δ₀,
      DiskPeano 2 (fun y => ι δ (B₀ δ*diskRadiusSquared y/2) - N)
        (C (ω δ) + C (ω₂ δ)*radiusSquaredPolynomial))
    (hSource : ∀ᶠ δ in 𝓝 δ₀,
      PeanoJet 2 (magneticPressureSource (B₀ δ) (ι δ) (I δ) (G δ) (P δ)
        (b δ ∘ transverseSlice 0)) (sourceJet δ))
    (hTube : ∀ᶠ δ in 𝓝 δ₀, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ∃ χ ρ, BoozerEquilibriumAt (B δ) (chart δ) (p δ) (b δ) (β δ) χ ρ
        (ι δ) (I δ) (G δ) (P δ) (transverseSlice t (r • w)) (B₀ δ) N)
    (hProfiles : ∀ᶠ δ in 𝓝 δ₀, 0 < B₀ δ ∧
      ContDiffOn ℝ 1 (ι δ) (Icc 0 (B₀ δ*a/2)) ∧
      ContDiffOn ℝ 2 (I δ) (Icc 0 (B₀ δ*a/2)) ∧
      ContDiffOn ℝ 2 (G δ) (Icc 0 (B₀ δ*a/2)) ∧
      ContDiffOn ℝ 2 (P δ) (Icc 0 (B₀ δ*a/2)))
    (hStrength : ∀ᶠ δ in 𝓝 δ₀, ContDiffAt ℝ 2 (bTrace δ) 0 ∧
      (∀ t : ℝ, ContDiffAt ℝ 2 (b δ ∘ transverseSlice t) 0) ∧
      (∀ᶠ y : Transverse in 𝓝 0, ∀ t : ℝ, bTrace δ y (t : AddCircle T) = b δ (transverseSlice t y)) ∧
      b δ (transverseSlice 0 0) ≠ 0 ∧
      ∀ t : ℝ, diskTaylor (b δ ∘ transverseSlice t) 2 = diskTaylor (b δ ∘ transverseSlice 0) 2) :
    ∀ k ≤ 2,
      let d := (2*Real.pi*Complex.I*m/T : ℂ)
      let u := uniformParameterAmplitude (βCoeff k) δ₀
      let v := uniformParameterAmplitude (restCoeff k) δ₀
      d*fourierCoefficientCLM m u.constant + fourierCoefficientCLM m v.constant = 0 ∧
      d*fourierCoefficientCLM m u.linear + fourierCoefficientCLM m v.linear = 0 ∧
      d*fourierCoefficientCLM m u.quadratic + fourierCoefficientCLM m v.quadratic = 0 := by
  intro k hk
  apply uniformParameterAmplitude_testedPressureCoefficient m _ (βCoeff k) (restCoeff k)
    (hReg k hk).1 (hReg k hk).2
  filter_upwards [hActual,hβ,hTrace,hTheta,hPitch,hSource,hTube,hProfiles,hStrength]
    with δ hδ hB hTr hTh hP hS hT hPr hSt
  obtain ⟨hB₀,hι,hI,hG,hp⟩ := hPr
  obtain ⟨hBA,hb,hbE,hb₀,hQA⟩ := hSt
  rw [(hδ k hk).1,(hδ k hk).2]
  exact boozerPressureRay_allModes_of_quadratic_qa m w hw (ω δ) (ω₂ δ) hB₀ ha hι hI hG hp
    hB hTr hTh hP hS hT hBA hb hbE hb₀ hQA k hk

/-- The compact β and flux coefficient constructions give the first
two parameter variations of the weak pressure row from quadratic
Taylor QA of the measured strength. -/
theorem compactFamily_weakPressureRay_parameterVariations_of_quadratic_qa
    {T : ℝ} [Fact (0 < T)] {δ₀ N a : ℝ} (ha : 0 < a)
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {V : Set Transverse}
    (hs : IsOpen s) (hδ₀ : δ₀ ∈ s) (hV : IsOpen V) (hV₀ : 0 ∈ V)
    {B chart : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ : ℝ → ℝ}
    (hβ : CompactSpatialDerivativeTraces K s 2 β)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPerGerm : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => β δ (T • basisPhi + z)) =ᶠ[𝓝 (transverseSlice t 0)] β δ)
    (hβTube : ∀ δ ∈ s, ∀ u ∈ V, ∀ t, ContDiffAt ℝ 2 (β δ) (transverseSlice t u))
    (hβPer : ∀ δ ∈ s, ∀ u ∈ V, Function.Periodic (fun t => β δ (transverseSlice t u)) T)
    (hB₀ : ContDiffAt ℝ 2 B₀ δ₀) (hPos : ∀ δ ∈ s, 0 < B₀ δ)
    (hω : ContDiffOn ℝ 2 (fun δ => ι δ 0-N) s)
    (hι : ∀ δ ∈ s, ContDiffOn ℝ 1 (ι δ) (Icc 0 (B₀ δ*a/2)))
    (hProfiles : ∀ δ ∈ s,
      ∀ f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ)), ContDiffOn ℝ 2 (f δ) (Icc 0 (B₀ δ*a/2)))
    (hD₂ : ∀ f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 1 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0) δ₀)
    (hD₄ : ∀ f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 2 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0/2) δ₀)
    (hX : ∀ δ ∈ s, ContDiffAt ℝ 2 (chart δ) (transverseSlice 0 0))
    (hB : ∀ δ ∈ s, ContinuousAt (B δ) (chart δ (transverseSlice 0 0)))
    (hb₀ : ∀ δ ∈ s, b δ (transverseSlice 0 0) ≠ 0)
    (hb : ∀ δ ∈ s, ContDiffAt ℝ 3 (b δ) (transverseSlice 0 0))
    (hbTube : ∀ δ ∈ s, ∀ u ∈ V, ∀ t, ContDiffAt ℝ 2 (b δ) (transverseSlice t u))
    (hbPer : ∀ δ ∈ s, ∀ u ∈ V, Function.Periodic (fun t => b δ (transverseSlice t u)) T)
    (hQA : ∀ δ ∈ s, ∀ t : ℝ,
      diskTaylor (b δ ∘ transverseSlice t) 2 = diskTaylor (b δ ∘ transverseSlice 0) 2)
    (hTube : ∀ δ ∈ s, ∀ u ∈ V, u ≠ 0 → ∀ t : ℝ,
      ∃ χ ρ, BoozerEquilibriumAt (B δ) (chart δ) (p δ) (b δ) (β δ) χ ρ
        (ι δ) (I δ) (G δ) (P δ) (transverseSlice t u) (B₀ δ) N)
    (W J : DiskPolynomial (uniformTraceFunctions (X := AddCircle T) δ₀))
    (hEval : ∀ δ ∈ s,
      let E := parameterTraceEvaluation δ₀ δ (0 : AddCircle T)
      MvPolynomial.map E W = MvPolynomial.map Complex.ofRealHom (boozerPitchTaylor (ι δ) (B₀ δ) N a) ∧
      MvPolynomial.map E J = MvPolynomial.map Complex.ofRealHom
        (boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) 0 a 0))
    (w : Transverse) (hw : w ≠ 0) :
    let source δ := magneticPressureSourceTargetJet (ι δ) (I δ) (G δ) (P δ) (β δ) (b δ)
      (B₀ δ) N 0 a
    ∃ A : ℝ → Transverse → C(AddCircle T,ℂ),
    ∃ βCoeff restCoeff : ℕ → ℝ → C(AddCircle T,ℂ),
      (∀ᶠ δ in 𝓝 δ₀, ContDiffAt ℝ 2 (A δ) 0 ∧
        ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
          A δ u (t : AddCircle T) = (β δ (transverseSlice t u) : ℂ)) ∧
      (∀ k ≤ 2, ContDiffAt ℝ 2 (βCoeff k) δ₀ ∧ ContDiffAt ℝ 2 (restCoeff k) δ₀) ∧
      (∀ k ≤ 2, ∀ᶠ δ in 𝓝 δ₀,
        βCoeff k δ = (k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => A δ (r • w)) 0 ∧
        restCoeff k δ = pitchPoloidalCoefficients (A δ) w (ι δ 0-N) k +
          ContinuousMap.const _ (eval w (homogeneousComponent k (source δ)) : ℂ)) ∧
      ∀ m : ℤ, ∀ k ≤ 2,
        let d := (2*Real.pi*Complex.I*m/T : ℂ)
        let u := uniformParameterAmplitude (βCoeff k) δ₀
        let v := uniformParameterAmplitude (restCoeff k) δ₀
        d*fourierCoefficientCLM m u.constant + fourierCoefficientCLM m v.constant = 0 ∧
        d*fourierCoefficientCLM m u.linear + fourierCoefficientCLM m v.linear = 0 ∧
        d*fourierCoefficientCLM m u.quadratic + fourierCoefficientCLM m v.quadratic = 0 := by
  classical
  intro source
  have hNear : ∀ᶠ δ in 𝓝 δ₀, δ ∈ s := hs.mem_nhds hδ₀
  have hNearV : ∀ᶠ u in 𝓝 (0 : Transverse), u ∈ V := hV.mem_nhds hV₀
  have hRay (v : Transverse) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r • v ∈ V := by
    have h : ContinuousAt (fun r : ℝ => r • v) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have ht := h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    exact ht.eventually (by simpa only [zero_smul] using hNearV)
  have hI₀ (δ : ℝ) (hδ : δ ∈ s) : I δ 0 = 0 := by
    have he (r : ℝ) : transverseSlice 0 (r • transverseBasis 0) = radialCoordinateTrace 0 r := by
      rw [transverseSlice_coordinates]
      simp [radialCoordinateTrace,transverseBasis]
    have hBase : transverseSlice 0 0 = radialCoordinateTrace 0 0 := by
      simpa only [zero_smul] using he 0
    have hn : (transverseBasis 0 : Transverse) ≠ 0 := by
      intro hz
      have h := congrFun hz (0 : Fin 2)
      simp [transverseBasis] at h
    have hp : 0 < B₀ δ := hPos δ hδ
    apply axisCurrent_eq_zero_of_mhd_ray (B₀ δ) N 0 (B₀ δ*a/2) hp (by positivity)
      (hBase ▸ hB δ hδ) (hBase ▸ hX δ hδ) (hProfiles δ hδ I (by simp)).continuousOn
    filter_upwards [hRay (transverseBasis 0), self_mem_nhdsWithin] with r hr hpos
    exact he r ▸ hTube δ hδ _ hr (smul_ne_zero (show 0 < r from hpos).ne' hn) 0
  have hTraces (δ : ℝ) : ∃ A D : Transverse → C(AddCircle T,ℂ), δ ∈ s →
      ContDiffOn ℝ 2 A V ∧
      (∀ u ∈ V, ∀ t : ℝ, A u (t : AddCircle T) = (β δ (transverseSlice t u) : ℂ)) ∧
      (∀ u ∈ V, ∀ t : ℝ, D u (t : AddCircle T) =
        (fderiv ℝ (β δ) (transverseSlice t u) basisPhi : ℂ)) := by
    by_cases hδ : δ ∈ s
    · obtain ⟨A,D,hA,hE,hD⟩ := betaDiskTraces_of_local_C2 hV (hβTube δ hδ) (hβPer δ hδ)
      exact ⟨A,D,fun _ => ⟨hA,hE,hD⟩⟩
    · exact ⟨0,0,fun h => (hδ h).elim⟩
  choose A D hAD using hTraces
  have hA (δ : ℝ) (hδ : δ ∈ s) : ContDiffAt ℝ 2 (A δ) 0 :=
    (hAD δ hδ).1.contDiffAt hNearV
  have hTrace (δ : ℝ) (hδ : δ ∈ s) : ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
      A δ u (t : AddCircle T) = (β δ (transverseSlice t u) : ℂ) :=
    hNearV.mono fun u hu => (hAD δ hδ).2.1 u hu
  have hStrengthTrace (δ : ℝ) : ∃ A : Transverse → C(AddCircle T,ℝ), δ ∈ s →
      ContDiffOn ℝ 2 A V ∧
      ∀ u ∈ V, ∀ t : ℝ, A u (t : AddCircle T) = b δ (transverseSlice t u) := by
    by_cases hδ : δ ∈ s
    · obtain ⟨A,hA,hE⟩ := pressureStrengthTrace_of_local_C2 hV (hbTube δ hδ) (hbPer δ hδ)
      exact ⟨A,fun _ => ⟨hA,hE⟩⟩
    · exact ⟨0,fun h => (hδ h).elim⟩
  choose strengthTrace hStrength using hStrengthTrace
  let ω := fun δ => ι δ 0-N
  let ω₂ := fun δ => iteratedDerivWithin 1 (fun q => ι δ (B₀ δ*q/2)-N) (Icc 0 a) 0
  have hCoeff (k : ℕ) : ∃ bₖ rₖ : ℝ → C(AddCircle T,ℂ), k ≤ 2 →
      (ContDiffAt ℝ 2 bₖ δ₀ ∧ ContDiffAt ℝ 2 rₖ δ₀) ∧
      ∀ᶠ δ in 𝓝 δ₀,
        bₖ δ = (k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => A δ (r • w)) 0 ∧
        rₖ δ = pitchPoloidalCoefficients (A δ) w (ω δ) k +
          ContinuousMap.const _ (eval w (homogeneousComponent k (source δ)) : ℂ) := by
    by_cases hk : k ≤ 2
    · obtain ⟨bₖ,pₖ,hbₖ,hpₖ,he⟩ := betaPressureRayCoefficients_of_compactFamily hβ hK hPerGerm
        (fun δ hδ t => hβTube δ hδ 0 hV₀ t) hA hTrace hω w k hk
      obtain ⟨sₖ,hsₖ,hsActual⟩ := magneticPressureSourceRayCoefficients_of_uniformTargets ha ι I G P β b
        B₀ hB₀ (hNear.mono hPos) (hNear.mono hProfiles) hD₂ hD₄ W J (hNear.mono hEval) w k
      let L : ℂ →L[ℝ] C(AddCircle T,ℂ) := ContinuousLinearMap.const ℝ (AddCircle T)
      refine ⟨bₖ,fun δ => pₖ δ + L (sₖ δ), fun _ => ⟨⟨hbₖ.contDiffAt hNear,
        (hpₖ.contDiffAt hNear).add (L.contDiff.contDiffAt.comp δ₀ hsₖ)⟩,?_⟩⟩
      filter_upwards [hNear,hsActual] with δ hδ hsδ
      exact ⟨(he δ hδ).1,congrArg₂ (· + ·) (he δ hδ).2 (congrArg L hsδ)⟩
    · exact ⟨0,0,fun h => (hk h).elim⟩
  choose βCoeff restCoeff hC using hCoeff
  refine ⟨A,βCoeff,restCoeff,hNear.mono (fun δ hδ => ⟨hA δ hδ,hTrace δ hδ⟩),
    fun k hk => (hC k hk).1,fun k hk => (hC k hk).2,fun m => ?_⟩
  apply actualWeakPressureRay_parameterVariations_of_quadratic_qa (βTrace := A) (βthetaTrace := D)
    (bTrace := strengthTrace) (a := a) ha
    (B := B) (chart := chart) (p := p) (b := b) (β := β) (ι := ι) (I := I) (G := G) (P := P)
    (B₀ := B₀) (N := N) (ω := ω) (ω₂ := ω₂) (sourceJet := source)
    m w hw βCoeff restCoeff
    (fun k hk => (hC k hk).1)
  · have h := (Filter.eventually_all_finset (Finset.range 3)).mpr
        (fun k hk => (hC k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).2)
    exact h.mono fun δ hδ k hk => hδ k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · exact hNear.mono hA
  · exact hNear.mono hTrace
  · exact hNear.mono fun δ hδ => (hRay w).mono (fun r hr => (hAD δ hδ).2.2 (r • w) hr)
  · exact hNear.mono fun δ hδ => by
      have h := boozerPitchTaylor_peano (B₀ δ) N a (hPos δ hδ) ha (hι δ hδ)
      simpa only [boozerPitchTaylor,Function.comp_apply,mul_zero,zero_div,ω,ω₂] using h
  · exact hNear.mono fun δ hδ => magneticPressureSource_peano_of_geometricTargets
      (hPos δ hδ) ha (hι δ hδ) (hProfiles δ hδ I (by simp)) (hProfiles δ hδ G (by simp))
      (hProfiles δ hδ P (by simp)) (hI₀ δ hδ) (hb₀ δ hδ) (hβTube δ hδ 0 hV₀ 0) (hb δ hδ)
  · refine hNear.mono (fun δ hδ => ?_)
    filter_upwards [hRay w,self_mem_nhdsWithin] with r hr hp t
    exact hTube δ hδ (r • w) hr (smul_ne_zero (show 0 < r from hp).ne' hw) t
  · exact hNear.mono fun δ hδ => ⟨hPos δ hδ,hι δ hδ,hProfiles δ hδ I (by simp),
      hProfiles δ hδ G (by simp),hProfiles δ hδ P (by simp)⟩
  · refine hNear.mono (fun δ hδ => ⟨(hStrength δ hδ).1.contDiffAt hNearV,?_,?_,hb₀ δ hδ,hQA δ hδ⟩)
    · intro t
      have hs : ContDiffAt ℝ 2 (transverseSlice t) 0 := by
        unfold transverseSlice
        fun_prop
      exact (hbTube δ hδ 0 hV₀ t).comp 0 hs
    · exact hNearV.mono fun u hu => (hStrength δ hδ).2 u hu

end
end GarrenBoozer.NearAxis
