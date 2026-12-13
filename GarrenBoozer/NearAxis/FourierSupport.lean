import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! A finite frequency equation, once obtained by linearization, forces a
continuous tangent to be a trigonometric polynomial. -/

namespace GarrenBoozer.NearAxis

open MeasureTheory AddCircle
open scoped BigOperators

theorem support_finite_of_polynomial_symbol {P : Polynomial ℂ} (hP : P ≠ 0)
    {coef : ℤ → ℂ} (exceptions : Finset ℤ)
    (h : ∀ m, m ∉ exceptions → P.eval ((m : ℂ) * Complex.I) * coef m = 0) :
    (Function.support coef).Finite := by
  have hinj : Function.Injective (fun m : ℤ ↦ (m : ℂ) * Complex.I) := by
    intro m n hmn
    exact Int.cast_injective (mul_right_cancel₀ Complex.I_ne_zero hmn)
  have hroots : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hP
  apply ((exceptions.finite_toSet).union (hroots.preimage hinj.injOn)).subset
  intro m hm
  by_cases hmEx : m ∈ exceptions
  · exact Or.inl hmEx
  · exact Or.inr ((mul_eq_zero.mp (h m hmEx)).resolve_right hm)

theorem reconstruct_of_fourier_support {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (s : Finset ℤ)
    (hs : ∀ n, n ∉ s → fourierCoeff (f : AddCircle T → ℂ) n = 0)
    (t : AddCircle T) :
    f t = ∑ n ∈ s, fourierCoeff (f : AddCircle T → ℂ) n • fourier n t := by
  have hsCoef : Summable (fourierCoeff (f : AddCircle T → ℂ)) := summable_of_ne_finset_zero hs
  have hsT := has_pointwise_sum_fourier_series_of_summable (f := f) hsCoef t
  have ht : ∀ n, n ∉ s → fourierCoeff (f : AddCircle T → ℂ) n • fourier n t = 0 := by
    intro n hn
    rw [hs n hn, zero_smul]
  exact hsT.unique (hasSum_sum_of_ne_finset_zero ht)

theorem reconstruct_of_polynomial_symbol {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) {P : Polynomial ℂ} (hP : P ≠ 0) (exceptions : Finset ℤ)
    (h : ∀ m, m ∉ exceptions → P.eval ((m : ℂ) * Complex.I) *
      fourierCoeff (f : AddCircle T → ℂ) m = 0) :
    ∃ s : Finset ℤ, (↑s : Set ℤ) = Function.support (fourierCoeff (f : AddCircle T → ℂ)) ∧
      ∀ t, f t = ∑ n ∈ s, fourierCoeff (f : AddCircle T → ℂ) n • fourier n t := by
  let hfinite := support_finite_of_polynomial_symbol hP exceptions h
  refine ⟨hfinite.toFinset, hfinite.coe_toFinset, fun t ↦ reconstruct_of_fourier_support f _ ?_ t⟩
  intro n hn
  by_contra hn0
  exact hn (hfinite.mem_toFinset.mpr hn0)

/-- Finite-support convolution for actual Fourier coefficients of a product. -/
theorem fourierCoeff_mul_of_finite_support {T : ℝ} [Fact (0 < T)]
    (f g : C(AddCircle T, ℂ)) (s t : Finset ℤ)
    (hs : ∀ n, n ∉ s → fourierCoeff (f : AddCircle T → ℂ) n = 0)
    (ht : ∀ n, n ∉ t → fourierCoeff (g : AddCircle T → ℂ) n = 0) (k : ℤ) :
    fourierCoeff (fun x ↦ f x * g x) k =
      ∑ mn ∈ s ×ˢ t, if mn.1 + mn.2 = k then
        fourierCoeff (f : AddCircle T → ℂ) mn.1 * fourierCoeff (g : AddCircle T → ℂ) mn.2 else 0 := by
  let a := fourierCoeff (f : AddCircle T → ℂ)
  let b := fourierCoeff (g : AddCircle T → ℂ)
  let term (mn : ℤ × ℤ) (x : AddCircle T) := (a mn.1 * b mn.2) * fourier (mn.1 + mn.2) x
  have hfun : (fun x ↦ f x * g x) = ∑ mn ∈ s ×ˢ t, term mn := by
    ext x
    rw [reconstruct_of_fourier_support f s hs x, reconstruct_of_fourier_support g t ht x]
    simp only [Finset.sum_apply, Finset.sum_product, smul_eq_mul, term]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    rw [fourier_add]
    change a m * fourier m x * (b n * fourier n x) = _
    ring
  rw [hfun, fourierCoeff.sum]
  · simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro mn _
    simp only [term, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
    by_cases h : mn.1 + mn.2 = k
    · simp [a, b, h]
    · simp [a, b, h, Ne.symm h]
  · intro mn _
    exact (continuous_const.mul (map_continuous (fourier (mn.1 + mn.2)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Weak differentiation on the circle tested against smooth periodic lifts.
The derivative of a test is recorded as another function on the circle. -/
def WeakToroidalDerivative {T : ℝ} [Fact (0 < T)] (f g : AddCircle T → ℂ) : Prop :=
  ∀ (η η' : AddCircle T → ℂ),
    (∀ n : ℕ, ContDiff ℝ n (fun t : ℝ ↦ η (t : AddCircle T))) →
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ η (s : AddCircle T)) (η' (t : AddCircle T)) t) →
    (∫ x, η x * g x ∂haarAddCircle) = -(∫ x, η' x * f x ∂haarAddCircle)

theorem fourierCoeff_weakToroidalDerivative {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℂ}
    (h : WeakToroidalDerivative f g) (m : ℤ) :
    fourierCoeff g m = (2 * Real.pi * Complex.I * m / T) * fourierCoeff f m := by
  let k : ℂ := -2 * Real.pi * Complex.I * m / T
  have hs (n : ℕ) : ContDiff ℝ n (fun t : ℝ ↦ fourier (-m) (t : AddCircle T)) := by
    have hofReal : ContDiff ℝ n (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
    simp_rw [fourier_coe_apply]
    fun_prop
  have htest := h (fourier (-m)) (fun x ↦ k * fourier (-m) x) hs (hasDerivAt_fourier_neg T m)
  simp only [fourierCoeff, smul_eq_mul]
  calc
    _ = -(∫ x, (k * fourier (-m) x) * f x ∂haarAddCircle) := htest
    _ = -(k * ∫ x, fourier (-m) x * f x ∂haarAddCircle) := by
      rw [← integral_const_mul]
      simp only [mul_assoc]
    _ = _ := by unfold k; ring

open scoped ComplexConjugate in
/-- Negative and positive coefficients of a real-valued periodic tangent are
complex conjugate. -/
theorem fourierCoeff_neg_of_real {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℂ)
    (hf : ∀ t, conj (f t) = f t) (m : ℤ) :
    fourierCoeff f (-m) = conj (fourierCoeff f m) := by
  simp only [fourierCoeff, neg_neg, smul_eq_mul, ← integral_conj, map_mul, hf, ← fourier_neg]

section CircularModes

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

theorem toroidalMultiplier_twoPi (m : ℤ) :
    (2 * Real.pi * Complex.I * m / ((2 * Real.pi : ℝ) : ℂ)) = (m : ℂ) * Complex.I := by
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Eq. `axis-symbol` for curvature, applied to the variation `−F″−F`. -/
theorem fourierCoeff_curvatureTangent {F F₁ F₂ : AddCircle (2 * Real.pi) → ℂ}
    (h₁ : WeakToroidalDerivative F F₁) (h₂ : WeakToroidalDerivative F₁ F₂)
    (hF : Integrable F haarAddCircle) (hF₂ : Integrable F₂ haarAddCircle) (m : ℤ) :
    fourierCoeff (fun t ↦ -(F₂ t + F t)) m = ((m : ℂ) ^ 2 - 1) * fourierCoeff F m := by
  have hFun : (fun t ↦ -(F₂ t + F t)) = fun t ↦ -1 * (F₂ + F) t := by
    funext t
    simp
  have hSquare : ((m : ℂ) * Complex.I) ^ 2 = -(m : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hFun, fourierCoeff.const_mul, fourierCoeff.add hF₂ hF, Pi.add_apply,
    fourierCoeff_weakToroidalDerivative h₂, fourierCoeff_weakToroidalDerivative h₁,
    toroidalMultiplier_twoPi, ← mul_assoc, ← pow_two, hSquare]
  ring

/-- Eq. `axis-symbol` for torsion, applied to the variation `G‴+G′`. -/
theorem fourierCoeff_torsionTangent {G G₁ G₂ G₃ : AddCircle (2 * Real.pi) → ℂ}
    (h₁ : WeakToroidalDerivative G G₁) (h₂ : WeakToroidalDerivative G₁ G₂)
    (h₃ : WeakToroidalDerivative G₂ G₃) (hG₁ : Integrable G₁ haarAddCircle)
    (hG₃ : Integrable G₃ haarAddCircle) (m : ℤ) :
    fourierCoeff (G₃ + G₁) m =
      ((m : ℂ) * Complex.I) * (1 - (m : ℂ) ^ 2) * fourierCoeff G m := by
  have hSquare : ((m : ℂ) * Complex.I) ^ 2 = -(m : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [fourierCoeff.add hG₃ hG₁, Pi.add_apply, fourierCoeff_weakToroidalDerivative h₃,
    fourierCoeff_weakToroidalDerivative h₂, fourierCoeff_weakToroidalDerivative h₁,
    toroidalMultiplier_twoPi, ← mul_assoc, ← mul_assoc, ← pow_two, hSquare]
  ring

/-- On a nonrigid frequency the two circular-axis response multipliers
are injective on the actual radial and vertical Fourier coefficients. -/
theorem nonRigidAxisVariation_zero_of_curvature_torsion {F F₁ F₂ G G₁ G₂ G₃ : AddCircle (2*Real.pi) → ℂ}
    (hF₁ : WeakToroidalDerivative F F₁) (hF₂ : WeakToroidalDerivative F₁ F₂)
    (hG₁ : WeakToroidalDerivative G G₁) (hG₂ : WeakToroidalDerivative G₁ G₂)
    (hG₃ : WeakToroidalDerivative G₂ G₃)
    (hF : Integrable F haarAddCircle) (hF₂i : Integrable F₂ haarAddCircle)
    (hG₁i : Integrable G₁ haarAddCircle) (hG₃i : Integrable G₃ haarAddCircle)
    (m : ℤ) (hm : 2 ≤ m.natAbs)
    (hκ : fourierCoeff (fun t => -(F₂ t+F t)) m = 0)
    (hτ : fourierCoeff (G₃+G₁) m = 0) : fourierCoeff F m = 0 ∧ fourierCoeff G m = 0 := by
  rw [fourierCoeff_curvatureTangent hF₁ hF₂ hF hF₂i] at hκ
  rw [fourierCoeff_torsionTangent hG₁ hG₂ hG₃ hG₁i hG₃i] at hτ
  have hm₀ : m ≠ 0 := by
    intro he
    simp [he] at hm
  have hsqZ : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hm)
  have hsq : (2 : ℝ)^2 ≤ (m : ℝ)^2 := by exact_mod_cast hsqZ
  have hFactor : (m : ℂ)^2-1 ≠ 0 := by
    have hr : (m : ℝ)^2-1 ≠ 0 := by nlinarith
    exact_mod_cast hr
  have hOther : (1 : ℂ)-(m : ℂ)^2 ≠ 0 := by
    intro he
    exact hFactor (by rw [← neg_sub, he, neg_zero])
  have hD : (m : ℂ)*Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm₀) Complex.I_ne_zero
  exact ⟨(mul_eq_zero.mp hκ).resolve_left hFactor,
    (mul_eq_zero.mp hτ).resolve_left (mul_ne_zero hD hOther)⟩

end CircularModes

end GarrenBoozer.NearAxis
