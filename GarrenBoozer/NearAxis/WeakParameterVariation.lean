import GarrenBoozer.NearAxis.UniformAmplitude
import GarrenBoozer.NearAxis.WeakTaylor

/-! The parameter variations of a weak toroidal equation are taken
after testing against a Fourier character. The test is a bounded
linear map in the uniform angular norm. -/

namespace GarrenBoozer.NearAxis

open Filter AddCircle
open scoped Topology

noncomputable section

theorem uniformAmplitude_weakAngularMode {T : ℝ} [Fact (0 < T)] {δ : ℝ}
    (f g : ℝ → C(AddCircle T, ℂ))
    (hf : ContDiffAt ℝ 2 f δ) (hg : ContDiffAt ℝ 2 g δ)
    (h : ∀ᶠ t in 𝓝 δ, WeakToroidalDerivative (f t) (g t))
    (m : ℤ) :
    let p := uniformParameterAmplitude f δ
    let q := uniformParameterAmplitude g δ
    let d := (2*Real.pi*Complex.I*m/T : ℂ)
    fourierCoefficientCLM m q.linear = d*fourierCoefficientCLM m p.linear ∧
      fourierCoefficientCLM m q.quadratic = d*fourierCoefficientCLM m p.quadratic := by
  intro p q d
  let L : C(AddCircle T, ℂ) →L[ℝ] ℂ := (fourierCoefficientCLM m).restrictScalars ℝ
  let M : C(AddCircle T, ℂ) →L[ℝ] ℂ := d • L
  have hEq : (fun t => L (g t)) =ᶠ[𝓝 δ] fun t => M (f t) := by
    filter_upwards [h] with t ht
    exact fourierCoeff_weakToroidalDerivative ht m
  have hFirst := hEq.deriv_eq
  rw [deriv_continuousTraceApply L (hg.differentiableAt (by norm_num)),
    deriv_continuousTraceApply M (hf.differentiableAt (by norm_num))] at hFirst
  have hSecond : iteratedDeriv 2 (fun t => L (g t)) δ = iteratedDeriv 2 (fun t => M (f t)) δ := by
    change iteratedDeriv (1+1) (fun t => L (g t)) δ = iteratedDeriv (1+1) (fun t => M (f t)) δ
    simp only [iteratedDeriv_succ' (n := 1), iteratedDeriv_one, hEq.deriv.deriv_eq]
  rw [secondDeriv_continuousTraceApply L hg, secondDeriv_continuousTraceApply M hf] at hSecond
  refine ⟨hFirst, ?_⟩
  change L ((1/2 : ℝ) • iteratedDeriv 2 g δ) = M ((1/2 : ℝ) • iteratedDeriv 2 f δ)
  rw [map_smul, map_smul, hSecond]

end

end GarrenBoozer.NearAxis
