import GarrenBoozer.Vacuum.ModalPotential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace GarrenBoozer.Vacuum

open Polynomial

noncomputable section

def angularMode (m : ℕ) (φ : ℝ) : ℂ := Complex.exp ((m : ℂ)*Complex.I*(φ : ℂ))

theorem angularMode_hasDerivAt (m : ℕ) (φ : ℝ) :
    HasDerivAt (angularMode m) (((m : ℂ)*Complex.I)*angularMode m φ) φ := by
  let d := (m : ℂ)*Complex.I
  have h := (HasDerivAt.const_mul d (hasDerivAt_id (φ : ℂ))).cexp
  have h' := h.comp_ofReal
  change HasDerivAt (fun t : ℝ => Complex.exp ((m : ℂ)*Complex.I*(t : ℂ)))
    (((m : ℂ)*Complex.I)*Complex.exp ((m : ℂ)*Complex.I*(φ : ℂ))) φ
  simpa [d,mul_comm] using h'

theorem angularMode_deriv (m : ℕ) (φ : ℝ) :
    deriv (angularMode m) φ = ((m : ℂ)*Complex.I)*angularMode m φ :=
  (angularMode_hasDerivAt m φ).deriv

theorem angularMode_deriv₂ (m : ℕ) (φ : ℝ) :
    deriv (deriv (angularMode m)) φ = -(m : ℂ)^2*angularMode m φ := by
  rw [show deriv (angularMode m) = (fun φ => ((m : ℂ)*Complex.I)*angularMode m φ)
      from funext (angularMode_deriv m),
    deriv_const_mul_field, angularMode_deriv]
  have h : (m : ℂ)*Complex.I*((m : ℂ)*Complex.I) = -(m : ℂ)^2 := by
    rw [mul_mul_mul_comm, Complex.I_mul_I]
    ring
  rw [← mul_assoc, h]

def cylindricalPotential (m : ℕ) (U : ℂ[X][X]) (R Z φ : ℝ) : ℂ :=
  U.evalEval (R : ℂ) (Z : ℂ) * angularMode m φ

/-- The exact cylindrical Laplacian of the modal potential is zero on
positive radius, with ordinary real-variable partial derivatives. -/
theorem cylindricalPotential_harmonic (m : ℕ) (U : ℂ[X][X]) (h : modalPde m U)
    (r z φ : ℝ) (hr : r ≠ 0) :
    let F := cylindricalPotential m U
    deriv (fun R => deriv (fun R' => F R' z φ) R) r +
      deriv (fun R => F R z φ) r / (r : ℂ) +
      deriv (fun Z => deriv (fun Z' => F r Z' φ) Z) z +
      deriv (fun θ => deriv (fun θ' => F r z θ') θ) φ / (r : ℂ)^2 = 0 := by
  have hm := eval_modalPde_real m U h r z hr
  simp only [cylindricalPotential]
  simp_rw [deriv_mul_const_field, deriv_const_mul_field]
  rw [angularMode_deriv₂]
  linear_combination angularMode m φ * hm

private theorem realPart_deriv {f : ℝ → ℂ} {v : ℂ} {x : ℝ} (h : HasDerivAt f v x) :
    HasDerivAt (fun t => (f t).re) v.re x := by
  have hh := (Complex.reCLM.hasFDerivAt.comp x h.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] using hh

/-- A real-valued harmonic potential, taking the real part after restoring
the angular Fourier factor. -/
def realCylindricalPotential (m : ℕ) (U : ℂ[X][X]) (R Z φ : ℝ) : ℝ :=
  (cylindricalPotential m U R Z φ).re

theorem realCylindricalPotential_harmonic (m : ℕ) (U : ℂ[X][X]) (h : modalPde m U)
    (r z φ : ℝ) (hr : r ≠ 0) :
    let F := realCylindricalPotential m U
    deriv (fun R => deriv (fun R' => F R' z φ) R) r +
      deriv (fun R => F R z φ) r / r +
      deriv (fun Z => deriv (fun Z' => F r Z' φ) Z) z +
      deriv (fun θ => deriv (fun θ' => F r z θ') θ) φ / r^2 = 0 := by
  have eqR (V : ℂ[X][X]) (R : ℝ) :
      deriv (fun t : ℝ => (V.evalEval (t : ℂ) (z : ℂ)*angularMode m φ).re) R =
        ((partialR V).evalEval (R : ℂ) (z : ℂ)*angularMode m φ).re :=
    (realPart_deriv ((hasDerivAt_partialR_real V R z).mul_const (angularMode m φ))).deriv
  have eqZ (V : ℂ[X][X]) (Z : ℝ) :
      deriv (fun t : ℝ => (V.evalEval (r : ℂ) (t : ℂ)*angularMode m φ).re) Z =
        (V.derivative.evalEval (r : ℂ) (Z : ℂ)*angularMode m φ).re :=
    (realPart_deriv ((hasDerivAt_partialZ_real V r Z).mul_const (angularMode m φ))).deriv
  let d := (m : ℂ)*Complex.I
  have eqφ (v : ℂ) (θ : ℝ) :
      deriv (fun t : ℝ => (v*angularMode m t).re) θ = ((v*d)*angularMode m θ).re := by
    simpa only [d, mul_assoc] using
      (realPart_deriv (HasDerivAt.const_mul v (angularMode_hasDerivAt m θ))).deriv
  have hdd : d^2 = -(m : ℂ)^2 := by
    unfold d
    rw [mul_pow, Complex.I_sq]
    ring
  have hMode := cylindricalPotential_harmonic m U h r z φ hr
  simp only [cylindricalPotential] at hMode
  simp only [deriv_mul_const_field, deriv_const_mul_field, angularMode_deriv₂,
    eval_partialR_real, eval_partialZ_real] at hMode
  have hReal := congrArg Complex.re hMode
  simp only [Complex.add_re, Complex.div_ofReal_re, Complex.zero_re,
    ← Complex.ofReal_pow] at hReal
  simp only [realCylindricalPotential, cylindricalPotential]
  simp_rw [eqR,eqZ,eqφ]
  have hφ :
      U.evalEval (r : ℂ) (z : ℂ)*d*d*angularMode m φ =
        U.evalEval (r : ℂ) (z : ℂ)*(-(m : ℂ)^2*angularMode m φ) := by
    rw [← hdd]
    ring
  rw [hφ]
  exact hReal

end
end GarrenBoozer.Vacuum
