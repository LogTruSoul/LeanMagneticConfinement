import GarrenBoozer.Vacuum.ToroidalReferencePitch

open Set

namespace GarrenBoozer.Vacuum

open Geometry Matrix

/-- The circular ODE with constant toroidal speed has the rotated unit
circle solution at the corresponding rescaled angle. -/
theorem scaledToroidalReferenceLine_rotation {q : ℝ → Vec3 ℝ} {G : ℝ} (hG : G ≠ 0)
    (h0 : q 0 = ![1,0,0])
    (hODE : ∀ t, HasDerivAt q (G • ![-q t 1,q t 0,0]) t) :
    ∀ t, q t = circleRadial (G*t) := by
  let r := fun t => q (G⁻¹*t)
  have hR (t : ℝ) : HasDerivAt r ![-r t 1,r t 0,0] t := by
    have hd := (hODE (G⁻¹*t)).scomp t ((hasDerivAt_id t).const_mul G⁻¹)
    rw [smul_smul,mul_one,inv_mul_cancel₀ hG,one_smul] at hd
    exact hd
  intro t
  have hInit : r 0 = ![1,0,0] := by simpa [r] using h0
  have hRel : r (G*t) = q t := by
    change q (G⁻¹*(G*t)) = q t
    rw [show G⁻¹*(G*t) = t from by field_simp]
  rw [← hRel,pureToroidalReferenceLine_rotation hR,hInit,circleRadial]
  ext i
  fin_cases i <;> simp

/-- A positively oriented periodic regular Boozer axis covers the
reference unit circle once, so its toroidal period factor is one. -/
theorem toroidalPeriod_eq_one_of_embedded_axis {q : ℝ → Vec3 ℝ} {G : ℝ} (hG : 0 < G)
    (h0 : q 0 = ![1,0,0]) (hPer : Function.Periodic q (2*Real.pi))
    (hInj : InjOn q (Ico 0 (2*Real.pi)))
    (hODE : ∀ t, HasDerivAt q (G • ![-q t 1,q t 0,0]) t) : G = 1 := by
  let P := 2*Real.pi
  have hP : 0 < P := by positivity
  have hOrbit := scaledToroidalReferenceLine_rotation hG.ne' h0 hODE
  have hReturn : q P = q 0 := by simpa [P] using hPer 0
  have hCos := congrFun hReturn (0 : Fin 3)
  rw [hOrbit P,h0] at hCos
  change Real.cos (G*P) = 1 at hCos
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff (G*P)).mp hCos
  have hEq : (k : ℝ) = G := (mul_right_cancel₀ hP.ne') hk
  have hOne : 1 ≤ G := by
    have hK : (0 : ℤ) < k := by exact_mod_cast (show 0 < (k : ℝ) by rwa [hEq])
    have := (show (1 : ℤ) ≤ k by omega)
    rw [← hEq]
    exact_mod_cast this
  by_contra hg
  have hGreater : 1 < G := lt_of_le_of_ne hOne (Ne.symm hg)
  have hInside : P/G ∈ Ico 0 P :=
    ⟨(div_pos hP hG).le,(div_lt_iff₀ hG).2 (by nlinarith)⟩
  have hZero : 0 ∈ Ico 0 P := ⟨le_rfl,hP⟩
  have hS : q (P/G) = q 0 := by
    rw [hOrbit (P/G),h0,show G*(P/G) = P from by field_simp]
    ext i
    fin_cases i <;> simp [P,circleRadial,Real.cos_two_pi,Real.sin_two_pi]
  exact (div_pos hP hG).ne' (hInj hInside hZero hS)

end GarrenBoozer.Vacuum
