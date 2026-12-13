import GarrenBoozer.NearAxis.ActualAmplitude
import GarrenBoozer.NearAxis.FourierAmplitude
import GarrenBoozer.NearAxis.ResidualVariation

/-! The parameter expansion of continuous angular functions. This
commutes with evaluation and uses the uniform norm of the trace space. -/

namespace GarrenBoozer.NearAxis

open Filter
open scoped Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def uniformParameterAmplitude (f : ℝ → C(X, ℂ)) (δ : ℝ) : AmplitudeTwo C(X, ℂ) :=
  ⟨f δ, deriv f δ, (1/2 : ℝ) • iteratedDeriv 2 f δ⟩

theorem deriv_continuousTraceApply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) {f : ℝ → E} {δ : ℝ} (h : DifferentiableAt ℝ f δ) :
    deriv (fun t => L (f t)) δ = L (deriv f δ) :=
  (L.hasFDerivAt.comp_hasDerivAt δ h.hasDerivAt).deriv

theorem secondDeriv_continuousTraceApply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) {f : ℝ → E} {δ : ℝ} (h : ContDiffAt ℝ 2 f δ) :
    iteratedDeriv 2 (fun t => L (f t)) δ = L (iteratedDeriv 2 f δ) := by
  have hFirst : deriv (fun t => L (f t)) =ᶠ[𝓝 δ] fun t => L (deriv f t) := by
    filter_upwards [h.eventually (by norm_num)] with t ht
    exact deriv_continuousTraceApply L (ht.differentiableAt (by norm_num))
  have hd : DifferentiableAt ℝ (deriv f) δ :=
    (h.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change iteratedDeriv (1+1) (fun t => L (f t)) δ = L (iteratedDeriv (1+1) f δ)
  simp only [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
  rw [hFirst.deriv_eq, deriv_continuousTraceApply L hd]

theorem uniformParameterAmplitude_evaluation {f : ℝ → C(X, ℂ)} {δ : ℝ}
    (h : ContDiffAt ℝ 2 f δ) (x : X) :
    let e : C(X, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ x
    let φ : parameterFunctions δ := ⟨fun t => f t x, e.contDiff.contDiffAt.comp δ h⟩
    let p := uniformParameterAmplitude f δ
    (⟨p.constant x, p.linear x, p.quadratic x⟩ : AmplitudeTwo ℂ) = parameterAmplitude δ φ := by
  intro e φ p
  apply AmplitudeTwo.ext
  · rfl
  · exact (deriv_continuousTraceApply e (h.differentiableAt (by norm_num))).symm
  · change ((1/2 : ℝ) • iteratedDeriv 2 f δ) x = iteratedDeriv 2 (fun t => f t x) δ / 2
    have hSecond : iteratedDeriv 2 (fun t => f t x) δ = (iteratedDeriv 2 f δ) x :=
      secondDeriv_continuousTraceApply e h
    rw [hSecond, ContinuousMap.smul_apply]
    simp [Complex.real_smul, div_eq_mul_inv, mul_comm]

/-- The uniform topology is used for the twice-differentiable family. -/
def uniformTraceFunctions (δ : ℝ) : Subring (ℝ → C(X, ℂ)) where
  carrier := {f | ContDiffAt ℝ 2 f δ}
  zero_mem' := by
    change ContDiffAt ℝ 2 (fun _ : ℝ => (0 : C(X, ℂ))) δ
    exact contDiffAt_const
  one_mem' := by
    change ContDiffAt ℝ 2 (fun _ : ℝ => (1 : C(X, ℂ))) δ
    exact contDiffAt_const
  add_mem' := by
    intro f g hf hg
    exact (show ContDiffAt ℝ 2 f δ from hf).add (show ContDiffAt ℝ 2 g δ from hg)
  neg_mem' := by
    intro f hf
    exact (show ContDiffAt ℝ 2 f δ from hf).neg
  mul_mem' := by
    intro f g hf hg
    exact (show ContDiffAt ℝ 2 f δ from hf).mul (show ContDiffAt ℝ 2 g δ from hg)

def parameterTracePointEvaluation (δ : ℝ) (x : X) :
    uniformTraceFunctions (X := X) δ →+* parameterFunctions δ where
  toFun f := ⟨fun t => f.1 t x, by
    let e : C(X, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ x
    have hf : ContDiffAt ℝ 2 f.1 δ := by
      have hm := f.2
      change f.1 ∈ (uniformTraceFunctions (X := X) δ).carrier at hm
      exact hm
    exact e.contDiff.contDiffAt.comp δ hf⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def amplitudeTraceEvaluation (x : X) : AmplitudeTwo C(X, ℂ) →+* AmplitudeTwo ℂ where
  toFun p := ⟨p.constant x, p.linear x, p.quadratic x⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [CompactSpace X] in
private theorem uniformAmplitude_ext {p q : AmplitudeTwo C(X, ℂ)}
    (h : ∀ x : X, amplitudeTraceEvaluation x p = amplitudeTraceEvaluation x q) : p = q := by
  apply AmplitudeTwo.ext
  · exact ContinuousMap.ext fun x => congrArg AmplitudeTwo.constant (h x)
  · exact ContinuousMap.ext fun x => congrArg AmplitudeTwo.linear (h x)
  · exact ContinuousMap.ext fun x => congrArg AmplitudeTwo.quadratic (h x)

private theorem amplitudeTraceEvaluation_uniform {δ : ℝ}
    (f : uniformTraceFunctions (X := X) δ) (x : X) :
    amplitudeTraceEvaluation x (uniformParameterAmplitude f.1 δ) =
      parameterAmplitude δ (parameterTracePointEvaluation δ x f) := by
  have hf : ContDiffAt ℝ 2 f.1 δ := by
    have hm := f.2
    change f.1 ∈ (uniformTraceFunctions (X := X) δ).carrier at hm
    exact hm
  exact uniformParameterAmplitude_evaluation hf x

/-- Expansion in the uniform norm commutes with every polynomial operation
on continuous angular traces. -/
def uniformParameterAmplitudeHom (δ : ℝ) :
    uniformTraceFunctions (X := X) δ →+* AmplitudeTwo C(X, ℂ) where
  toFun f := uniformParameterAmplitude f.1 δ
  map_zero' := by
    apply uniformAmplitude_ext
    intro x
    change amplitudeTraceEvaluation x (uniformParameterAmplitude (0 : uniformTraceFunctions δ).1 δ) = 0
    rw [amplitudeTraceEvaluation_uniform, map_zero, map_zero]
  map_one' := by
    apply uniformAmplitude_ext
    intro x
    change amplitudeTraceEvaluation x (uniformParameterAmplitude (1 : uniformTraceFunctions δ).1 δ) = 1
    rw [amplitudeTraceEvaluation_uniform, map_one, map_one]
  map_add' f g := by
    apply uniformAmplitude_ext
    intro x
    rw [map_add]
    change amplitudeTraceEvaluation x (uniformParameterAmplitude (f+g).1 δ) =
      amplitudeTraceEvaluation x (uniformParameterAmplitude f.1 δ) +
        amplitudeTraceEvaluation x (uniformParameterAmplitude g.1 δ)
    simp only [amplitudeTraceEvaluation_uniform, map_add]
  map_mul' f g := by
    apply uniformAmplitude_ext
    intro x
    rw [map_mul]
    change amplitudeTraceEvaluation x (uniformParameterAmplitude (f*g).1 δ) =
      amplitudeTraceEvaluation x (uniformParameterAmplitude f.1 δ) *
        amplitudeTraceEvaluation x (uniformParameterAmplitude g.1 δ)
    simp only [amplitudeTraceEvaluation_uniform, map_mul]

theorem uniformParameterAmplitudeHom_of_vanishing {δ : ℝ}
    {f : uniformTraceFunctions (X := X) δ} (h : f.1 =ᶠ[𝓝 δ] 0) :
    uniformParameterAmplitudeHom δ f = 0 := by
  apply uniformAmplitude_ext
  intro x
  change amplitudeTraceEvaluation x (uniformParameterAmplitude f.1 δ) = 0
  rw [amplitudeTraceEvaluation_uniform]
  apply parameterAmplitude_of_vanishing
  filter_upwards [h] with t ht
  exact congrArg (fun v : C(X, ℂ) => v x) ht

theorem uniformParameterAmplitudeHom_angleIndependent {δ : ℝ}
    (f : uniformTraceFunctions (X := X) δ) (x₀ : X)
    (h : ∀ᶠ t in 𝓝 δ, ∀ x, f.1 t x = f.1 t x₀) (x : X) :
    amplitudeTraceEvaluation x (uniformParameterAmplitudeHom δ f) =
      amplitudeTraceEvaluation x₀ (uniformParameterAmplitudeHom δ f) := by
  change amplitudeTraceEvaluation x (uniformParameterAmplitude f.1 δ) =
    amplitudeTraceEvaluation x₀ (uniformParameterAmplitude f.1 δ)
  rw [amplitudeTraceEvaluation_uniform, amplitudeTraceEvaluation_uniform]
  apply parameterAmplitude_eventuallyEq
  filter_upwards [h] with t ht
  exact ht x

/-- Evaluation at an actual parameter and angular coordinate. -/
def parameterTraceEvaluation (δ t : ℝ) (x : X) : uniformTraceFunctions (X := X) δ →+* ℂ where
  toFun f := f.1 t x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The first variation of data which are genuinely real stays real
after passage to the complex angular trace ring. -/
theorem uniformParameterAmplitudeHom_linear_conj {δ : ℝ}
    (f : uniformTraceFunctions (X := X) δ) (x : X)
    (h : ∀ᶠ t in 𝓝 δ, Complex.conjLIE (f.1 t x) = f.1 t x) :
    Complex.conjLIE ((uniformParameterAmplitudeHom δ f).linear x) =
      (uniformParameterAmplitudeHom δ f).linear x := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  let E : C(X,ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ x
  have he : (fun t => (L.comp E) (f.1 t)) =ᶠ[𝓝 δ] fun t => E (f.1 t) := h
  have hd := (show ContDiffAt ℝ 2 f.1 δ from f.2).differentiableAt (by norm_num)
  have h' := he.deriv_eq
  rw [deriv_continuousTraceApply (L.comp E) hd,deriv_continuousTraceApply E hd] at h'
  exact h'

open MvPolynomial in
theorem uniformAmplitude_polynomialJet_of_pointwise {δ : ℝ} {n : ℕ}
    (p : DiskPolynomial (uniformTraceFunctions (X := X) δ))
    (h : ∀ᶠ t in 𝓝 δ, ∀ x : X, JetEq n (MvPolynomial.map (parameterTraceEvaluation δ t x) p) 0) :
    JetEq n (MvPolynomial.map (uniformParameterAmplitudeHom δ) p) 0 := by
  intro j hj
  rw [coeff_map, MvPolynomial.coeff_zero]
  apply uniformParameterAmplitudeHom_of_vanishing
  filter_upwards [h] with t ht
  apply ContinuousMap.ext
  intro x
  have h₀ := ht x j hj
  rw [coeff_map, MvPolynomial.coeff_zero] at h₀
  exact h₀

set_option synthInstance.maxHeartbeats 45000 in
set_option maxHeartbeats 400000 in
/-- All four geometric jets transfer from their exact pointwise
identities to uniform angular traces of the two parameter variations. -/
theorem uniformAmplitude_geometricRows {δ : ℝ}
    (q : DiskJetData (uniformTraceFunctions (X := X) δ))
    (L κ τ : uniformTraceFunctions (X := X) δ)
    (p rhsJ rhsS rhsA rhsC : DiskPolynomial (uniformTraceFunctions (X := X) δ))
    (h : ∀ᶠ t in 𝓝 δ, ∀ x : X,
      let f := parameterTraceEvaluation δ t x
      let r := q.map f
      JetEq 2 (r.rawJacobian (f L) (f κ) (f τ) (MvPolynomial.map f rhsJ)) 0 ∧
      JetEq 3 (r.rawMetric (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhsS)) 0 ∧
      JetEq 3 (r.rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhsA) 0) 0 ∧
      JetEq 3 (r.rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhsC) 1) 0) :
    let f := uniformParameterAmplitudeHom (X := X) δ
    let r := q.map f
    JetEq 2 (r.rawJacobian (f L) (f κ) (f τ) (MvPolynomial.map f rhsJ)) 0 ∧
    JetEq 3 (r.rawMetric (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhsS)) 0 ∧
    JetEq 3 (r.rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhsA) 0) 0 ∧
    JetEq 3 (r.rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhsC) 1) 0 := by
  intro f r
  refine ⟨?_, ?_, ?_, ?_⟩
  · change JetEq 2 ((q.map f).rawJacobian (f L) (f κ) (f τ) (MvPolynomial.map f rhsJ)) 0
    rw [← DiskJetData.map_rawJacobian]
    apply uniformAmplitude_polynomialJet_of_pointwise
    filter_upwards [h] with t ht x
    rw [DiskJetData.map_rawJacobian]
    exact (ht x).1
  · change JetEq 3 ((q.map f).rawMetric (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhsS)) 0
    rw [← DiskJetData.map_rawMetric]
    apply uniformAmplitude_polynomialJet_of_pointwise
    filter_upwards [h] with t ht x
    rw [DiskJetData.map_rawMetric]
    exact (ht x).2.1
  · change JetEq 3 ((q.map f).rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhsA) 0) 0
    rw [← DiskJetData.map_rawCovariant]
    apply uniformAmplitude_polynomialJet_of_pointwise
    filter_upwards [h] with t ht x
    rw [DiskJetData.map_rawCovariant]
    exact (ht x).2.2.1
  · change JetEq 3 ((q.map f).rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhsC) 1) 0
    rw [← DiskJetData.map_rawCovariant]
    apply uniformAmplitude_polynomialJet_of_pointwise
    filter_upwards [h] with t ht x
    rw [DiskJetData.map_rawCovariant]
    exact (ht x).2.2.2

end

end GarrenBoozer.NearAxis
