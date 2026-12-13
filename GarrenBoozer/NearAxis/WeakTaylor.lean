import GarrenBoozer.NearAxis.FourierSupport
import GarrenBoozer.NearAxis.RadialTaylor

/-! A weak toroidal derivative can be taken after radial Taylor extraction in
the uniform topology. Only the undifferentiated coefficient needs a Peano jet. -/

namespace GarrenBoozer.NearAxis

open Asymptotics Filter AddCircle MeasureTheory
open scoped Topology BigOperators

private noncomputable def fourierCoefficientLinearMap {T : ℝ} [Fact (0 < T)] (m : ℤ) :
    C(AddCircle T, ℂ) →ₗ[ℂ] ℂ where
  toFun f := fourierCoeff (f : AddCircle T → ℂ) m
  map_add' f g := by
    have hc (h : C(AddCircle T, ℂ)) : Integrable (h : AddCircle T → ℂ) haarAddCircle :=
      h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact congrFun (fourierCoeff.add (hc f) (hc g)) m
  map_smul' c f := fourierCoeff.const_smul f c m

noncomputable def fourierCoefficientCLM {T : ℝ} [Fact (0 < T)] (m : ℤ) :
    C(AddCircle T, ℂ) →L[ℂ] ℂ :=
  (fourierCoefficientLinearMap m).mkContinuous 1 (by
    intro f
    simp only [one_mul]
    change ‖fourierCoeff (f : AddCircle T → ℂ) m‖ ≤ ‖f‖
    unfold fourierCoeff
    have hbound : ∀ᵐ x : AddCircle T ∂haarAddCircle, ‖fourier (-m) x • f x‖ ≤ ‖f‖ :=
      ae_of_all _ (fun x ↦ by
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        exact f.norm_coe_le_norm x)
    simpa using norm_integral_le_of_norm_le_const hbound)

theorem fourierCoefficientCLM_apply {T : ℝ} [Fact (0 < T)] (m : ℤ) (f : C(AddCircle T, ℂ)) :
    fourierCoefficientCLM m f = fourierCoeff (f : AddCircle T → ℂ) m := rfl

/-- Testing a weak toroidal derivative through radial order `n`. The ordinary
spatial derivative of the final retained radial coefficient is unnecessary. -/
theorem weakToroidal_derivative_radialTaylor {T : ℝ} [Fact (0 < T)]
    {β : ℝ → C(AddCircle T, ℂ)} {βφ : ℝ → AddCircle T → ℂ} {c : ℕ → C(AddCircle T, ℂ)}
    {n : ℕ} (m : ℤ)
    (hWeak : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), WeakToroidalDerivative (β r) (βφ r))
    (hβ : (fun r ↦ β r - ∑ k ∈ Finset.range (n + 1), r ^ k • c k)
      =o[𝓝[>] (0 : ℝ)] fun r ↦ r ^ n) :
    let d : ℂ := 2 * Real.pi * Complex.I * m / T
    (fun r ↦ fourierCoeff (βφ r) m - ∑ k ∈ Finset.range (n + 1),
      r ^ k • (d * fourierCoeff (c k : AddCircle T → ℂ) m)) =o[𝓝[>] (0 : ℝ)] fun r ↦ r ^ n := by
  intro d
  have hFC := radialTaylor_apply_continuousLinearMap ((fourierCoefficientCLM m).restrictScalars ℝ) hβ
  refine (hFC.const_mul_left d).congr' ?_ EventuallyEq.rfl
  filter_upwards [hWeak] with r hr
  simp only [ContinuousLinearMap.coe_restrictScalars', fourierCoefficientCLM_apply]
  rw [fourierCoeff_weakToroidalDerivative hr m, mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_smul_comm]

end GarrenBoozer.NearAxis
