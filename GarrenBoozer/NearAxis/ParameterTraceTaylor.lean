import GarrenBoozer.NearAxis.ParameterTaylor
import GarrenBoozer.Foundations.CompactTrace

/-! The spatial derivative norms of a family control its actual Taylor
coefficients at any point of a compact toroidal trace. -/

namespace GarrenBoozer.NearAxis

open Filter MvPolynomial
open scoped Topology BigOperators Nat

noncomputable section

/-- All of the spatial derivative traces with their finite product of
uniform norms. This space also contains arbitrary trace data so that
evaluation and taking derivatives are continuous linear operations. -/
abbrev FiniteDiskDerivativeTraces (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  ∀ i : Fin (n+1), C(X, Transverse [×i.val]→L[ℝ] ℝ)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private def derivativeTraceAt (n : ℕ) (i : Fin (n+1)) (x : X) :
    FiniteDiskDerivativeTraces X n →L[ℝ] (Transverse [×i.val]→L[ℝ] ℝ) :=
  (ContinuousMap.evalCLM ℝ x).comp (ContinuousLinearMap.proj (R := ℝ) i)

theorem contDiffAt_diskTaylor_of_uniformDerivativeTraces
    {n : ℕ} {δ : ℝ} {j : WithTop ℕ∞} {F : ℝ → X → Transverse → ℝ}
    {traces : ℝ → FiniteDiskDerivativeTraces X n} (x : X) (α : Fin 2 →₀ ℕ)
    (hReg : ContDiffAt ℝ j traces δ)
    (hTraces : ∀ᶠ t : ℝ in 𝓝 δ, ∀ i : Fin (n+1),
      traces t i x = iteratedFDeriv ℝ i.val (F t x) 0) :
    ContDiffAt ℝ j (fun t => (diskTaylor (F t x) n).coeff α) δ := by
  apply contDiffAt_diskTaylor_parameter α
  intro k hk
  let i : Fin (n+1) := ⟨k, Nat.lt_succ_iff.mpr hk⟩
  have h := (derivativeTraceAt n i x).contDiff.contDiffAt.comp δ hReg
  apply h.congr_of_eventuallyEq
  filter_upwards [hTraces] with t ht
  exact (ht i).symm

omit [CompactSpace X] in
theorem hasDerivAt_diskTaylor_of_uniformDerivativeTraces
    {n : ℕ} {δ : ℝ} {F : ℝ → X → Transverse → ℝ} {F₁ : X → Transverse → ℝ}
    {traces : ℝ → FiniteDiskDerivativeTraces X n} {variation : FiniteDiskDerivativeTraces X n}
    (x : X) (α : Fin 2 →₀ ℕ)
    (hReg : HasDerivAt traces variation δ)
    (hTraces : ∀ᶠ t : ℝ in 𝓝 δ, ∀ i : Fin (n+1),
      traces t i x = iteratedFDeriv ℝ i.val (F t x) 0)
    (hVariation : ∀ i : Fin (n+1), variation i x = iteratedFDeriv ℝ i.val (F₁ x) 0) :
    HasDerivAt (fun t => (diskTaylor (F t x) n).coeff α) ((diskTaylor (F₁ x) n).coeff α) δ := by
  apply hasDerivAt_diskTaylor_parameter α
  intro k hk
  let i : Fin (n+1) := ⟨k, Nat.lt_succ_iff.mpr hk⟩
  let E : FiniteDiskDerivativeTraces X n →L[ℝ] (Transverse [×i.val]→L[ℝ] ℝ) :=
    derivativeTraceAt n i x
  have h : HasDerivAt (fun t => E (traces t)) (E variation) δ := by
    apply HasFDerivAtFilter.of_isLittleOTVS
    have hReg' : HasFDerivAtFilter traces (ContinuousLinearMap.toSpanSingleton ℝ variation)
        (𝓝 δ ×ˢ pure δ) := hReg.hasFDerivAt
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, map_sub, map_smul] using
      E.isBigOTVS_fun_comp.trans_isLittleOTVS hReg'.isLittleOTVS
  have h' : HasDerivAt (fun t => traces t i x) (iteratedFDeriv ℝ k (F₁ x) 0) δ := by
    rw [← hVariation i]
    exact h
  apply h'.congr_of_eventuallyEq
  filter_upwards [hTraces] with t ht
  exact (ht i).symm

private def angularMultilinearEvaluation (k : ℕ) (idx : Fin k → Fin 2) :
    C(X, Transverse [×k]→L[ℝ] ℝ) →L[ℝ] C(X, ℝ) :=
  ContinuousLinearMap.compLeftContinuous ℝ X
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Transverse) ℝ
      (fun i => Pi.single (idx i) 1))

/-- The entire angular trace of a transverse Taylor coefficient in the
uniform norm. The finite product of spatial derivative traces is its
continuous linear source. -/
def diskTaylorAngularTrace (n : ℕ) (a : Fin 2 →₀ ℕ) :
    FiniteDiskDerivativeTraces X n →L[ℝ] C(X, ℝ) :=
  ∑ k : Fin (n+1), ∑ idx : Fin k.val → Fin 2,
    ((k.val ! : ℝ)⁻¹ * (∏ j, (MvPolynomial.X (idx j) : DiskPolynomial ℝ)).coeff a) •
      (angularMultilinearEvaluation k.val idx).comp (ContinuousLinearMap.proj (R := ℝ) k)

theorem diskTaylorAngularTrace_evaluation {n : ℕ} (a : Fin 2 →₀ ℕ)
    (p : FiniteDiskDerivativeTraces X n) (θ : X) (f : Transverse → ℝ)
    (h : ∀ k : Fin (n+1), p k θ = iteratedFDeriv ℝ k.val f 0) :
    diskTaylorAngularTrace n a p θ = (diskTaylor f n).coeff a := by
  rw [coeff_diskTaylor_formula]
  simp only [diskTaylorAngularTrace, sum_apply, ContinuousMap.sum_apply,
    smul_apply, ContinuousMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  have hEval (k : Fin (n+1)) (idx : Fin k.val → Fin 2) :
      angularMultilinearEvaluation k.val idx (p k) θ =
        iteratedFDeriv ℝ k.val f 0 (fun i => Pi.single (idx i) 1) := by
    change p k θ (fun i => Pi.single (idx i) 1) = _
    rw [h k]
  simp only [hEval, smul_eq_mul]
  let term (k : ℕ) := ∑ idx : Fin k → Fin 2,
    (k ! : ℝ)⁻¹ * (∏ j, (MvPolynomial.X (idx j) : DiskPolynomial ℝ)).coeff a *
      iteratedFDeriv ℝ k f 0 (fun i => Pi.single (idx i) 1)
  change (∑ k : Fin (n+1), term k.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro idx _
  ring

theorem contDiffAt_diskTaylorAngularTrace {n : ℕ} {δ : ℝ} {j : WithTop ℕ∞}
    {p : ℝ → FiniteDiskDerivativeTraces X n}
    (hp : ContDiffAt ℝ j p δ) (a : Fin 2 →₀ ℕ) :
    ContDiffAt ℝ j (fun t => diskTaylorAngularTrace n a (p t)) δ := by
  let L : FiniteDiskDerivativeTraces X n →L[ℝ] C(X, ℝ) := diskTaylorAngularTrace n a
  exact L.contDiff.contDiffAt.comp δ hp

end

end GarrenBoozer.NearAxis
