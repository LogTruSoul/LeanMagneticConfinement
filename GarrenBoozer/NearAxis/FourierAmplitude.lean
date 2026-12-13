import GarrenBoozer.NearAxis.AmplitudeTruncation
import GarrenBoozer.NearAxis.WeakTaylor
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! Extracting a highest first-order Fourier mode and its doubled mode
commutes with the second-order amplitude algebra. The lower Fourier
modes and the zero mode remain free in the actual angular functions. -/

namespace GarrenBoozer.NearAxis

open AddCircle

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

abbrev AngularAmplitude (T : ℝ) := AmplitudeTwo C(AddCircle T, ℂ)

/-- Evaluation of the zeroth parameter coefficient at the reference
angle. It is used on families with constant reference traces. -/
def angularReferenceValue : AngularAmplitude T →+* ℂ where
  toFun p := p.constant 0
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def supportedWithin (m : ℤ) (f : C(AddCircle T, ℂ)) : Prop :=
  ∀ n, n ∉ Finset.Icc (-m) m → fourierCoefficientCLM n f = 0

private theorem fourierCoefficient_const_left (m : ℤ) {f g : C(AddCircle T, ℂ)}
    (hf : ∀ θ, f θ = f 0) :
    fourierCoefficientCLM m (f*g) = f 0 * fourierCoefficientCLM m g := by
  have he : f*g = f 0 • g := by ext θ; simp [hf θ, smul_eq_mul]
  rw [he, map_smul, smul_eq_mul]

private theorem fourierCoefficient_const_right (m : ℤ) {f g : C(AddCircle T, ℂ)}
    (hg : ∀ θ, g θ = g 0) :
    fourierCoefficientCLM m (f*g) = fourierCoefficientCLM m f * g 0 := by
  rw [mul_comm, fourierCoefficient_const_left m hg, mul_comm]

theorem fourierCoefficient_mul_topAmplitude (m : ℤ) (hm : 0 ≤ m)
    {f g : C(AddCircle T, ℂ)} (hf : supportedWithin m f) (hg : supportedWithin m g) :
    fourierCoefficientCLM (2*m) (f*g) = fourierCoefficientCLM m f * fourierCoefficientCLM m g := by
  let s := Finset.Icc (-m) m
  have hf' : ∀ n, n ∉ s → fourierCoeff (f : AddCircle T → ℂ) n = 0 := by
    intro n hn
    rw [← fourierCoefficientCLM_apply]
    exact hf n hn
  have hg' : ∀ n, n ∉ s → fourierCoeff (g : AddCircle T → ℂ) n = 0 := by
    intro n hn
    rw [← fourierCoefficientCLM_apply]
    exact hg n hn
  simp only [fourierCoefficientCLM_apply, ContinuousMap.coe_mul, Pi.mul_def]
  rw [fourierCoeff_mul_of_finite_support f g s s hf' hg' (2*m), Finset.sum_eq_single (m,m)]
  · simp [two_mul]
  · intro n hn hne
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hn
    have ha' := (Finset.mem_Icc.mp ha).2
    have hb' := (Finset.mem_Icc.mp hb).2
    rw [if_neg]
    intro he
    exact hne (Prod.ext (by omega) (by omega))
  · intro hno
    exfalso
    exact hno (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩)

/-- The constant background, Fourier mode `m` at first order, and
Fourier mode `2m` at second order, in the same amplitude normalization. -/
def highestFourierAmplitude (m : ℤ) (p : AngularAmplitude T) : AmplitudeTwo ℂ :=
  ⟨p.constant 0, fourierCoefficientCLM m p.linear, fourierCoefficientCLM (2*m) p.quadratic⟩

theorem fourierCoefficient_angleIndependent (m : ℤ) (hm : m ≠ 0)
    (f : C(AddCircle T, ℂ)) (hf : ∀ θ, f θ = f 0) : fourierCoefficientCLM m f = 0 := by
  have he : (f : AddCircle T → ℂ) = fun _ => f 0 := funext hf
  rw [fourierCoefficientCLM_apply, he, fourierCoeff_const]
  simp [hm]

/-- Axisymmetric changes of a background profile have zero coefficient
in both nonzero frequencies of the highest-mode calculation. -/
theorem highestFourierAmplitude_angleIndependent (m : ℤ) (hm : m ≠ 0) (p : AngularAmplitude T)
    (h₁ : ∀ θ, p.linear θ = p.linear 0) (h₂ : ∀ θ, p.quadratic θ = p.quadratic 0) :
    highestFourierAmplitude m p = AmplitudeTwo.scalar (p.constant 0) := by
  ext
  · rfl
  · exact fourierCoefficient_angleIndependent m hm p.linear h₁
  · exact fourierCoefficient_angleIndependent (2*m) (mul_ne_zero (by decide) hm) p.quadratic h₂

theorem highestFourierAmplitude_mul (m : ℤ) (hm : 0 ≤ m) (p q : AngularAmplitude T)
    (hp₀ : ∀ θ, p.constant θ = p.constant 0) (hq₀ : ∀ θ, q.constant θ = q.constant 0)
    (hp₁ : supportedWithin m p.linear) (hq₁ : supportedWithin m q.linear) :
    highestFourierAmplitude m (p*q) = highestFourierAmplitude m p * highestFourierAmplitude m q := by
  ext
  · rfl
  · change fourierCoefficientCLM m (p.constant*q.linear+p.linear*q.constant) = _
    rw [map_add, fourierCoefficient_const_left m hp₀, fourierCoefficient_const_right m hq₀]
    rfl
  · change fourierCoefficientCLM (2*m) (p.constant*q.quadratic+p.linear*q.linear+p.quadratic*q.constant) = _
    rw [map_add, map_add, fourierCoefficient_const_left (2*m) hp₀,
      fourierCoefficient_mul_topAmplitude m hm hp₁ hq₁, fourierCoefficient_const_right (2*m) hq₀]
    rfl

theorem highestFourierAmplitude_angle_of_coefficients {m : ℤ} {p pθ : AngularAmplitude T}
    (h₀ : pθ.constant 0 = 0)
    (h₁ : fourierCoefficientCLM m pθ.linear =
      (2*Real.pi*Complex.I*m/T)*fourierCoefficientCLM m p.linear)
    (h₂ : fourierCoefficientCLM (2*m) pθ.quadratic =
      (2*Real.pi*Complex.I*(2*m : ℤ)/T)*fourierCoefficientCLM (2*m) p.quadratic) :
    highestFourierAmplitude m pθ =
      AmplitudeTwo.angle (2*Real.pi*Complex.I*m/T) (highestFourierAmplitude m p) := by
  ext
  · exact h₀
  · exact h₁
  · simp only [highestFourierAmplitude, AmplitudeTwo.angle]
    rw [h₂]
    push_cast
    ring

theorem highestFourierAmplitude_angle {m : ℤ} {p pθ : AngularAmplitude T}
    (h₀ : pθ.constant 0 = 0)
    (h₁ : WeakToroidalDerivative p.linear pθ.linear)
    (h₂ : WeakToroidalDerivative p.quadratic pθ.quadratic) :
    highestFourierAmplitude m pθ =
      AmplitudeTwo.angle (2*Real.pi*Complex.I*m/T) (highestFourierAmplitude m p) :=
  highestFourierAmplitude_angle_of_coefficients h₀
    (fourierCoeff_weakToroidalDerivative h₁ m) (fourierCoeff_weakToroidalDerivative h₂ (2*m))

private def boundedAngularAmplitude (m : ℤ) (p : AngularAmplitude T) : Prop :=
  (∀ θ, p.constant θ = p.constant 0) ∧ supportedWithin m p.linear

/-- Angle-independent backgrounds and bounded first variations form a
ring. The second variations may be arbitrary periodic functions. -/
def boundedAngularAmplitudes (m : ℤ) : Subring (AngularAmplitude T) where
  carrier := {p | boundedAngularAmplitude m p}
  zero_mem' := by
    exact ⟨fun _ => rfl, fun n _ => map_zero (fourierCoefficientCLM n)⟩
  one_mem' := by
    exact ⟨fun _ => rfl, fun n _ => map_zero (fourierCoefficientCLM n)⟩
  add_mem' := by
    intro p q hp hq
    have hp' : boundedAngularAmplitude m p := hp
    have hq' : boundedAngularAmplitude m q := hq
    refine ⟨fun θ => ?_, fun n hn => ?_⟩
    · change p.constant θ+q.constant θ = p.constant 0+q.constant 0
      rw [hp'.1 θ, hq'.1 θ]
    · change fourierCoefficientCLM n (p.linear+q.linear) = 0
      rw [map_add, hp'.2 n hn, hq'.2 n hn, add_zero]
  neg_mem' := by
    intro p hp
    have hp' : boundedAngularAmplitude m p := hp
    refine ⟨fun θ => ?_, fun n hn => ?_⟩
    · change -p.constant θ = -p.constant 0
      rw [hp'.1 θ]
    · change fourierCoefficientCLM n (-p.linear) = 0
      rw [map_neg, hp'.2 n hn, neg_zero]
  mul_mem' := by
    intro p q hp hq
    have hp' : boundedAngularAmplitude m p := hp
    have hq' : boundedAngularAmplitude m q := hq
    refine ⟨fun θ => ?_, fun n hn => ?_⟩
    · change p.constant θ*q.constant θ = p.constant 0*q.constant 0
      rw [hp'.1 θ, hq'.1 θ]
    · change fourierCoefficientCLM n (p.constant*q.linear+p.linear*q.constant) = 0
      rw [map_add, fourierCoefficient_const_left n hp'.1, fourierCoefficient_const_right n hq'.1,
        hp'.2 n hn, hq'.2 n hn, zero_mul, mul_zero, add_zero]

/-- Fourier projection to a highest first-order mode commutes with
every polynomial residual evaluated on these actual angular functions. -/
def highestFourierAmplitudeHom (m : ℤ) (hm : 0 ≤ m) :
    boundedAngularAmplitudes (T := T) m →+* AmplitudeTwo ℂ where
  toFun p := highestFourierAmplitude m p.1
  map_zero' := by ext <;> first | rfl | exact map_zero _
  map_one' := by ext <;> first | rfl | exact map_zero _
  map_add' p q := by ext <;> first | rfl | exact map_add _ _ _
  map_mul' p q :=
    highestFourierAmplitude_mul m hm p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2

/-- A constant angular background allows Fourier reduction of the
linear equations at every mode, before any support bound is proved. -/
def constantBackgroundAmplitudes (T : ℝ) : Subring (AngularAmplitude T) where
  carrier := {p | ∀ θ, p.constant θ = p.constant 0}
  zero_mem' := fun _ => rfl
  one_mem' := fun _ => rfl
  add_mem' := by
    intro p q hp hq θ
    change p.constant θ+q.constant θ = p.constant 0+q.constant 0
    rw [hp θ, hq θ]
  neg_mem' := by
    intro p hp θ
    change -p.constant θ = -p.constant 0
    rw [hp θ]
  mul_mem' := by
    intro p q hp hq θ
    change p.constant θ*q.constant θ = p.constant 0*q.constant 0
    rw [hp θ, hq θ]

/-- Projection to the zeroth and first variation at one Fourier mode.
The target has square-zero first-order elements. -/
def firstFourierAmplitudeHom (m : ℤ) : constantBackgroundAmplitudes T →+* TrivSqZeroExt ℂ ℂ where
  toFun p := (p.1.constant 0, fourierCoefficientCLM m p.1.linear)
  map_zero' := by ext <;> first | rfl | exact map_zero _
  map_one' := by ext <;> first | rfl | exact map_zero _
  map_add' p q := by ext <;> first | rfl | exact map_add _ _ _
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · rfl
    · change fourierCoefficientCLM m (p.1.constant*q.1.linear+p.1.linear*q.1.constant) =
        p.1.constant 0 * fourierCoefficientCLM m q.1.linear +
          fourierCoefficientCLM m p.1.linear * q.1.constant 0
      rw [map_add, fourierCoefficient_const_left m p.2, fourierCoefficient_const_right m q.2]

end

end GarrenBoozer.NearAxis
