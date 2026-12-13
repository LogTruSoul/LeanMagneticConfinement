import GarrenBoozer.NearAxis.WeakTaylor

/-! Coefficient extraction from the magnetic differential residual after
testing the weak toroidal derivative against each Fourier mode. -/

namespace GarrenBoozer.NearAxis

open Asymptotics Filter AddCircle Polynomial MeasureTheory
open scoped Topology BigOperators Nat

private theorem complex_radial_coefficients_eq_zero {c : ℕ → ℂ} {n : ℕ}
    (hc : (fun r : ℝ => ∑ k ∈ Finset.range (n+1), r^k • c k)
      =o[𝓝[>] (0 : ℝ)] (fun r => r^n)) :
    ∀ k ≤ n, c k = 0 := by
  have hLinear (L : ℂ →L[ℝ] ℝ) (k : ℕ) (hk : k ≤ n) : L (c k) = 0 := by
    let p : ℝ[X] := ∑ j ∈ Finset.range (n+1), Polynomial.monomial j (L (c j))
    have hdeg : p.natDegree ≤ n := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j hj
      exact (Polynomial.natDegree_monomial_le (L (c j))).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hp := (L.isBigO_comp (fun r : ℝ => ∑ j ∈ Finset.range (n+1), r^j • c j)
      (𝓝[>] (0 : ℝ))).trans_isLittleO hc
    have hval : (fun r : ℝ => p.eval r) =o[𝓝[>] 0] (fun r => r^n) := by
      refine hp.congr_left (fun r => ?_)
      simp only [p, map_sum, map_smul, Polynomial.eval_finsetSum, Polynomial.eval_monomial, smul_eq_mul]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    have hzero := polynomial_eq_zero_of_radial_isLittleO hdeg hval
    have he : p.coeff k = L (c k) := by
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro h
        exact (h (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))).elim
    rw [hzero] at he
    simpa using he.symm
  intro k hk
  exact Complex.ext (hLinear Complex.reCLM k hk) (hLinear Complex.imCLM k hk)

/-- An off-axis weak pressure residual which vanishes at a mode gives an
exact zero at each retained radial coefficient. The inputs are Peano jets
of the undifferentiated β and the rest of the residual. -/
theorem weakPressureRow_coefficients {T : ℝ} [Fact (0 < T)] {n : ℕ}
    {β rest : ℝ → C(AddCircle T, ℂ)} {βφ : ℝ → AddCircle T → ℂ}
    {b a : ℕ → C(AddCircle T, ℂ)} (m : ℤ)
    (hWeak : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), WeakToroidalDerivative (β r) (βφ r))
    (hb : (fun r => β r - ∑ k ∈ Finset.range (n+1), r^k • b k)
      =o[𝓝[>] (0 : ℝ)] (fun r => r^n))
    (ha : (fun r => rest r - ∑ k ∈ Finset.range (n+1), r^k • a k)
      =o[𝓝[>] (0 : ℝ)] (fun r => r^n))
    (hRaw : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      fourierCoeff (βφ r) m + fourierCoeff (rest r : AddCircle T → ℂ) m = 0) :
    let d : ℂ := 2*Real.pi*Complex.I*m/T
    ∀ k ≤ n, d * fourierCoeff (b k : AddCircle T → ℂ) m +
      fourierCoeff (a k : AddCircle T → ℂ) m = 0 := by
  intro d
  have hφ := weakToroidal_derivative_radialTaylor m hWeak hb
  have hRest := radialTaylor_apply_continuousLinearMap ((fourierCoefficientCLM m).restrictScalars ℝ) ha
  simp only [ContinuousLinearMap.coe_restrictScalars', fourierCoefficientCLM_apply] at hRest
  apply complex_radial_coefficients_eq_zero (n := n)
  refine (hφ.add hRest).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [hRaw] with r hr
  simp only [smul_add, Finset.sum_add_distrib]
  linear_combination -hr

/-- The exact pointwise residual gives the tested equations for genuine
finite radial Taylor coefficients. The toroidal derivative itself only
needs the weak integration by parts identity and integrability. -/
theorem weakPressureRow_taylor_of_vanishing {T : ℝ} [Fact (0 < T)] {n : ℕ}
    {β rest : ℝ → C(AddCircle T, ℂ)} {βφ : ℝ → AddCircle T → ℂ}
    {a : ℕ → C(AddCircle T, ℂ)} (m : ℤ) (hβ : ContDiffAt ℝ n β 0)
    (hrest : (fun r => rest r - ∑ k ∈ Finset.range (n+1), r^k • a k)
      =o[𝓝[>] (0 : ℝ)] (fun r => r^n))
    (hWeak : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), WeakToroidalDerivative (β r) (βφ r))
    (hIntegrable : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), MeasureTheory.Integrable (βφ r) haarAddCircle)
    (hRaw : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ θ : AddCircle T, βφ r θ + rest r θ = 0) :
    let d : ℂ := 2*Real.pi*Complex.I*m/T
    ∀ (k : ℕ), k ≤ n →
      d * fourierCoeff (((k ! : ℝ)⁻¹ • iteratedDeriv k β 0 : C(AddCircle T, ℂ)) :
          AddCircle T → ℂ) m +
        fourierCoeff (a k : AddCircle T → ℂ) m = 0 := by
  apply weakPressureRow_coefficients m hWeak
    (radialTaylor_littleO_of_contDiffAt hβ) hrest
  filter_upwards [hIntegrable, hRaw] with r hInt hEq
  have hRestInt : MeasureTheory.Integrable (rest r : AddCircle T → ℂ) haarAddCircle :=
    (rest r).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (fourierCoeff (βφ r) + fourierCoeff (rest r : AddCircle T → ℂ)) m = 0
  rw [← congrFun (fourierCoeff.add hInt hRestInt) m]
  have hZero : (βφ r + (rest r : AddCircle T → ℂ)) = 0 := funext hEq
  rw [hZero]
  simp [fourierCoeff]

end GarrenBoozer.NearAxis
