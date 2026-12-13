import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace GarrenBoozer.Generic

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- When the two linear columns have a shared pole direction, their two-row
minor has only a simple pole. -/
theorem common_pole_minor_cleared (u v s t a b : K[X]) (α β : K) :
    ∃ P : K[X], ∀ d : K, d ≠ 0 →
      d*((u.eval d+α*a.eval d/d)*(t.eval d+β*b.eval d/d) -
        (v.eval d+α*b.eval d/d)*(s.eval d+β*a.eval d/d)) = P.eval d := by
  refine ⟨X*(u*t-v*s) + C β*(u*b-v*a) + C α*(a*t-b*s), ?_⟩
  intro d hd
  simp
  field_simp
  ring

/-- The even part cancels a simple Laurent pole. Its polynomial numerator
is the odd difference and vanishes at zero. -/
theorem polynomial_even_part_of_simple_pole [CharZero K] (p : K[X]) :
    ∃ E : K[X], ∀ d : K, d ≠ 0 →
      (p.eval d/d + p.eval (-d)/(-d))/2 = E.eval d := by
  have h : X ∣ p-p.comp (-X) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [eval_comp]
  obtain ⟨q,hq⟩ := h
  refine ⟨C (2⁻¹ : K)*q, ?_⟩
  intro d hd
  have ht := congrArg (Polynomial.eval d) hq
  simp [eval_comp] at ht
  rw [eval_mul, eval_C]
  field_simp
  linear_combination ht

/-- In an even frequency chart, cancellation at degree six and vanishing at
degree five lower the degree bound to four. -/
theorem degree_four_after_leading_cancellation (p q : K[X]) (α : K)
    (hp : p.natDegree ≤ 6) (hq : q.natDegree ≤ 6)
    (hp₅ : p.coeff 5 = 0) (hq₅ : q.coeff 5 = 0) (h₆ : p.coeff 6 = α*q.coeff 6) :
    (p-C α*q).natDegree ≤ 4 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_sub, coeff_C_mul]
  by_cases hn₅ : n = 5
  · subst n
    simp [hp₅,hq₅]
  by_cases hn₆ : n = 6
  · subst n
    simp [h₆]
  have hn' : 6 < n := by omega
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn'), coeff_eq_zero_of_natDegree_lt (hq.trans_lt hn')]
  simp

/-- Clearing a simple pole in each column produces a single polynomial
whose value is the frequency cubed times the modal determinant. -/
theorem determinant_clear_three_poles (P : Matrix (Fin 3) (Fin 3) K[X]) :
    ∀ d : K, d ≠ 0 →
      P.det.eval d = d^3 * Matrix.det (fun i j : Fin 3 => (P i j).eval d/d) := by
  intro d hd
  let M : Matrix (Fin 3) (Fin 3) K := fun i j => (P i j).eval d/d
  have hmap : P.map (Polynomial.eval d) = d • M := by
    ext i j
    change (P i j).eval d = d*((P i j).eval d/d)
    field_simp
  change (Polynomial.evalRingHom d) P.det = _
  rw [RingHom.map_det]
  change (P.map (Polynomial.eval d)).det = _
  rw [hmap, Matrix.det_smul]
  simp [M]

end
end GarrenBoozer.Generic
