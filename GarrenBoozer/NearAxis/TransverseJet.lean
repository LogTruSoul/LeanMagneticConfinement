import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Finite transverse jets represented by bivariate polynomials. The comparison
of derivatives deliberately consumes one additional input order. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial
open scoped BigOperators

abbrev DiskPolynomial (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K

variable {K : Type*} [CommSemiring K]

/-- Equal coefficients up to the indicated total transverse degree. -/
def JetEq (n : ℕ) (p q : DiskPolynomial K) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, d.degree ≤ n → p.coeff d = q.coeff d

noncomputable def truncate (n : ℕ) (p : DiskPolynomial K) : DiskPolynomial K :=
  ∑ k ∈ Finset.range (n + 1), homogeneousComponent k p

theorem coeff_truncate (n : ℕ) (p : DiskPolynomial K) (d : Fin 2 →₀ ℕ) :
    (truncate n p).coeff d = if d.degree ≤ n then p.coeff d else 0 := by
  classical
  simp [truncate, coeff_homogeneousComponent]

theorem truncate_jetEq (n : ℕ) (p : DiskPolynomial K) : JetEq n (truncate n p) p := by
  intro d hd
  simp [coeff_truncate, hd]

theorem truncate_totalDegree_le (n : ℕ) (p : DiskPolynomial K) : (truncate n p).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro i hi
  exact (homogeneousComponent_isHomogeneous i p).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem JetEq.truncate_eq {n : ℕ} {p q : DiskPolynomial K} (h : JetEq n p q) :
    truncate n p = truncate n q := by
  ext d
  by_cases hd : d.degree ≤ n
  · simp [coeff_truncate, hd, h d hd]
  · simp [coeff_truncate, hd]

theorem JetEq.add {n : ℕ} {p₁ p₂ q₁ q₂ : DiskPolynomial K} (hp : JetEq n p₁ p₂)
    (hq : JetEq n q₁ q₂) : JetEq n (p₁ + q₁) (p₂ + q₂) := by
  intro d hd
  simp [hp d hd, hq d hd]

theorem JetEq.mul {n : ℕ} {p₁ p₂ q₁ q₂ : DiskPolynomial K} (hp : JetEq n p₁ p₂)
    (hq : JetEq n q₁ q₂) : JetEq n (p₁ * q₁) (p₂ * q₂) := by
  intro d hd
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  have hdeg := congrArg (Finsupp.degree (σ := Fin 2)) (Finset.mem_antidiagonal.mp hab)
  simp only [map_add] at hdeg
  rw [hp _ (by omega), hq _ (by omega)]

theorem JetEq.pderiv {n : ℕ} {p q : DiskPolynomial K} (h : JetEq (n + 1) p q)
    (j : Fin 2) : JetEq n (pderiv j p) (pderiv j q) := by
  intro d hd
  rw [coeff_pderiv, coeff_pderiv, h _ (by simpa using hd)]

theorem truncate_pderiv (n : ℕ) (p : DiskPolynomial K) (j : Fin 2) :
    truncate n (pderiv j (truncate (n + 1) p)) = truncate n (pderiv j p) :=
  ((truncate_jetEq (n + 1) p).pderiv j).truncate_eq

end GarrenBoozer.NearAxis
