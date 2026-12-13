import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace GarrenBoozer.Vacuum

noncomputable section

/-- Coefficients in the order 20,11,02,30,21,12,03 of eq. (vacrows). -/
structure Jets (𝕜 : Type) where
  g20 : 𝕜
  g11 : 𝕜
  g02 : 𝕜
  g30 : 𝕜
  g21 : 𝕜
  g12 : 𝕜
  g03 : 𝕜

def Jets.map (f : 𝕜 → 𝕝) (g : Jets 𝕜) : Jets 𝕝 :=
  ⟨f g.g20, f g.g11, f g.g02, f g.g30, f g.g21, f g.g12, f g.g03⟩

def row1 [Add 𝕜] (g : Jets 𝕜) : 𝕜 := g.g20 + g.g02
def row2 [DivisionRing 𝕜] (g : Jets 𝕜) : 𝕜 := g.g11 / 2 + g.g21 + 3 * g.g03
def row3 [Semiring 𝕜] (g : Jets 𝕜) : 𝕜 := 4 * g.g20 + 3 * g.g02 + 3 * g.g30 + g.g12

/-- The quadratic Gram form, expressed as a sum of real squares. -/
def energy₂ (a b c : ℝ) : ℝ := (2 * (a+c)^2 + (a-c)^2 + b^2) / 8

/-- The cubic Gram form, expressed as a sum of real squares. -/
def energy₃ (a b c d : ℝ) : ℝ := (4*a^2 + (a+c)^2 + (b+d)^2 + 4*d^2) / 16

def quadraticSq (g : Jets ℂ) : ℝ :=
  energy₂ g.g20.re g.g11.re g.g02.re + energy₂ g.g20.im g.g11.im g.g02.im

def cubicSq (g : Jets ℂ) : ℝ :=
  energy₃ g.g30.re g.g21.re g.g12.re g.g03.re +
    energy₃ g.g30.im g.g21.im g.g12.im g.g03.im

/-- The explicit weighted right inverse of the three vacuum constraint rows. -/
def best [DivisionRing 𝕜] (u v w : 𝕜) : Jets 𝕜 :=
  ⟨(5*u+w)/17, 2*v/17, (12*u-w)/17, (-14*u+4*w)/17,
   4*v/17, (-14*u+4*w)/17, 4*v/17⟩

theorem best_rows [Field 𝕜] [CharZero 𝕜] (u v w : 𝕜) :
    row1 (best u v w) = u ∧ row2 (best u v w) = v ∧ row3 (best u v w) = w := by
  constructor
  · unfold row1 best
    ring
  constructor
  · unfold row2 best
    ring
  · unfold row3 best
    ring

private theorem real_gap (g : Jets ℝ) :
    let u := row1 g
    let v := row2 g
    let w := row3 g
    let h := best u v w
    energy₂ g.g20 g.g11 g.g02 + energy₃ g.g30 g.g21 g.g12 g.g03 =
      (83*u^2 - 28*u*w + 4*w^2)/136 + v^2/34 +
      energy₂ (g.g20-h.g20) (g.g11-h.g11) (g.g02-h.g02) +
      energy₃ (g.g30-h.g30) (g.g21-h.g21) (g.g12-h.g12) (g.g03-h.g03) := by
  unfold row1 row2 row3 best energy₂ energy₃
  ring

private theorem real_joint (g : Jets ℝ) (x F G : ℝ)
    (h1 : row1 g = (x-1)*F) (h2 : row2 g = -(x-1)*x*G)
    (h3 : row3 g = -(x-1)*x*F) :
    (x-1)^2 * ((4*x^2+28*x+83)/136 * F^2 + x^2/34 * G^2) ≤
      energy₂ g.g20 g.g11 g.g02 + energy₃ g.g30 g.g21 g.g12 g.g03 := by
  have he := real_gap g
  dsimp only at he
  rw [h1, h2, h3] at he
  rw [he]
  let h := best ((x-1)*F) (-(x-1)*x*G) (-(x-1)*x*F)
  have hq : 0 ≤ energy₂ (g.g20-h.g20) (g.g11-h.g11) (g.g02-h.g02) := by
    unfold energy₂
    positivity
  have hc : 0 ≤ energy₃ (g.g30-h.g30) (g.g21-h.g21) (g.g12-h.g12) (g.g03-h.g03) := by
    unfold energy₃
    positivity
  dsimp only [h] at hq hc
  linarith only [hq, hc]

private theorem row1_re (g : Jets ℂ) : row1 (g.map Complex.re) = (row1 g).re := by
  simp [row1, Jets.map]

private theorem row1_im (g : Jets ℂ) : row1 (g.map Complex.im) = (row1 g).im := by
  simp [row1, Jets.map]

private theorem row2_re (g : Jets ℂ) : row2 (g.map Complex.re) = (row2 g).re := by
  simp [row2, Jets.map, div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]

private theorem row2_im (g : Jets ℂ) : row2 (g.map Complex.im) = (row2 g).im := by
  simp [row2, Jets.map, div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]

private theorem row3_re (g : Jets ℂ) : row3 (g.map Complex.re) = (row3 g).re := by
  simp [row3, Jets.map, Complex.mul_re]

private theorem row3_im (g : Jets ℂ) : row3 (g.map Complex.im) = (row3 g).im := by
  simp [row3, Jets.map, Complex.mul_im]

def optimalSq (x : ℝ) (F G : ℂ) : ℝ :=
  (x-1)^2 * ((4*x^2+28*x+83)/136 * Complex.normSq F + x^2/34 * Complex.normSq G)

/-- The joint sharp lower bound of Theorem 2, at the level of its three jet rows. -/
theorem joint_bound (g : Jets ℂ) (x : ℝ) (F G : ℂ)
    (h1 : row1 g = ((x-1 : ℝ) : ℂ)*F)
    (h2 : row2 g = ((-(x-1)*x : ℝ) : ℂ)*G)
    (h3 : row3 g = ((-(x-1)*x : ℝ) : ℂ)*F) :
    optimalSq x F G ≤ quadraticSq g + cubicSq g := by
  have hr := real_joint (g.map Complex.re) x F.re G.re
    (by simp [row1_re, h1, Complex.mul_re])
    (by simp [row2_re, h2, Complex.mul_re])
    (by simp [row3_re, h3, Complex.mul_re])
  have hi := real_joint (g.map Complex.im) x F.im G.im
    (by simp [row1_im, h1, Complex.mul_im])
    (by simp [row2_im, h2, Complex.mul_im])
    (by simp [row3_im, h3, Complex.mul_im])
  simp only [Jets.map] at hr hi
  unfold optimalSq quadraticSq cubicSq
  rw [Complex.normSq_apply, Complex.normSq_apply]
  linarith only [hr, hi]

/-- The bound is realized among the solutions of the finite linear system. -/
theorem joint_jet_attainment (x : ℝ) (F G : ℂ) :
    ∃ g : Jets ℂ, row1 g = ((x-1 : ℝ) : ℂ)*F ∧
      row2 g = ((-(x-1)*x : ℝ) : ℂ)*G ∧ row3 g = ((-(x-1)*x : ℝ) : ℂ)*F ∧
      quadraticSq g + cubicSq g = optimalSq x F G := by
  let u := ((x-1 : ℝ) : ℂ)*F
  let v := ((-(x-1)*x : ℝ) : ℂ)*G
  let w := ((-(x-1)*x : ℝ) : ℂ)*F
  obtain ⟨h1,h2,h3⟩ := best_rows u v w
  refine ⟨best u v w, h1, h2, h3, ?_⟩
  unfold quadraticSq cubicSq optimalSq energy₂ energy₃ best u v w
  simp [Complex.normSq_apply, div_eq_mul_inv, Complex.mul_re, Complex.mul_im,
    Complex.inv_re, Complex.inv_im]
  ring

/-- The sharp squared quadratic-sector bound follows from the first row alone. -/
theorem quadratic_bound (g : Jets ℂ) (x : ℝ) (F : ℂ)
    (h : row1 g = ((x-1 : ℝ) : ℂ)*F) :
    (x-1)^2 * Complex.normSq F / 4 ≤ quadraticSq g := by
  have hr : g.g20.re + g.g02.re = (x-1)*F.re := by
    simpa [row1, Complex.mul_re] using congrArg Complex.re h
  have hi : g.g20.im + g.g02.im = (x-1)*F.im := by
    simpa [row1, Complex.mul_im] using congrArg Complex.im h
  unfold quadraticSq energy₂
  rw [hr, hi, Complex.normSq_apply]
  linarith only [sq_nonneg (g.g20.re-g.g02.re), sq_nonneg g.g11.re,
    sq_nonneg (g.g20.im-g.g02.im), sq_nonneg g.g11.im]

private theorem cubic_row_gap (a b c d : ℝ) :
    energy₃ a b c d - (b+3*d)^2/32 =
      (4*a^2 + (a+c)^2)/16 + (b-d)^2/32 := by
  unfold energy₃
  ring

/-- With zero quadratic jet, the sharp squared cubic-sector bound follows from row 2. -/
theorem cubic_bound (g : Jets ℂ) (x : ℝ) (G : ℂ) (hm : g.g11 = 0)
    (h : row2 g = ((-(x-1)*x : ℝ) : ℂ)*G) :
    (x*(x-1))^2 * Complex.normSq G / 32 ≤ cubicSq g := by
  have heq : g.g21 + 3*g.g03 = ((-(x-1)*x : ℝ) : ℂ)*G := by
    simpa [row2, hm] using h
  have hr := congrArg Complex.re heq
  have hi := congrArg Complex.im heq
  simp [Complex.mul_re] at hr
  simp [Complex.mul_im] at hi
  have hr' := cubic_row_gap g.g30.re g.g21.re g.g12.re g.g03.re
  have hi' := cubic_row_gap g.g30.im g.g21.im g.g12.im g.g03.im
  rw [hr] at hr'
  rw [hi] at hi'
  unfold cubicSq
  rw [Complex.normSq_apply]
  linarith only [hr', hi', sq_nonneg g.g30.re, sq_nonneg (g.g30.re+g.g12.re),
    sq_nonneg (g.g21.re-g.g03.re), sq_nonneg g.g30.im,
    sq_nonneg (g.g30.im+g.g12.im), sq_nonneg (g.g21.im-g.g03.im)]

/-- The minimum joint coefficient at unit displacement, in squared units. -/
theorem all_modes_bound (x : ℝ) (hx : 4 ≤ x) (F G : ℂ) :
    144/34 * (Complex.normSq F + Complex.normSq G) ≤ optimalSq x F G := by
  have hs : 12 ≤ x*(x-1) := by
    nlinarith only [hx, sq_nonneg (x-4)]
  have hsq : 144 ≤ (x*(x-1))^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ x*(x-1)+12 by linarith)]
  have hF := Complex.normSq_nonneg F
  have hG := Complex.normSq_nonneg G
  have ha := mul_nonneg (sub_nonneg.mpr hsq) (add_nonneg hF hG)
  have hb : 0 ≤ (28*x+83) * ((x-1)^2 * Complex.normSq F) :=
    mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hF)
  unfold optimalSq
  linarith only [ha, hb]

/-- The all-mode lower bound is realized in the finite rows by the vertical polarization. -/
theorem vertical_mode_two (G : ℂ) :
    optimalSq 4 0 G = 144/34 * Complex.normSq G := by
  simp [optimalSq]
  ring

end
end GarrenBoozer.Vacuum
