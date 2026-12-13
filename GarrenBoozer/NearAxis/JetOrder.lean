import GarrenBoozer.NearAxis.TransverseJet
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Lower order estimates for transverse jet products and differentiations. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

def VanishesBelow {K : Type*} [CommSemiring K] (n : ℕ) (p : DiskPolynomial K) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, d.degree < n → p.coeff d = 0

variable {K : Type*} [CommSemiring K]

theorem VanishesBelow.mono {n m : ℕ} {p : DiskPolynomial K}
    (h : VanishesBelow n p) (hn : m ≤ n) : VanishesBelow m p :=
  fun d hd ↦ h d (hd.trans_le hn)

theorem VanishesBelow.zero (n : ℕ) : VanishesBelow n (0 : DiskPolynomial K) := by
  intro d _
  simp

theorem vanishesBelow_zero (p : DiskPolynomial K) : VanishesBelow 0 p := by
  intro d hd
  omega

theorem VanishesBelow.add {n : ℕ} {p q : DiskPolynomial K}
    (hp : VanishesBelow n p) (hq : VanishesBelow n q) : VanishesBelow n (p + q) := by
  intro d hd
  simp [hp d hd, hq d hd]

theorem VanishesBelow.mul {n m : ℕ} {p q : DiskPolynomial K}
    (hp : VanishesBelow n p) (hq : VanishesBelow m q) : VanishesBelow (n + m) (p * q) := by
  intro d hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have hdeg := congrArg (Finsupp.degree (σ := Fin 2)) (Finset.mem_antidiagonal.mp hab)
  simp only [map_add] at hdeg
  by_cases ha : ab.1.degree < n
  · rw [hp _ ha, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem VanishesBelow.pderiv {n : ℕ} {p : DiskPolynomial K}
    (hp : VanishesBelow (n + 1) p) (i : Fin 2) : VanishesBelow n (pderiv i p) := by
  intro d hd
  rw [coeff_pderiv, hp _ (by simpa using hd), zero_mul]

theorem VanishesBelow.homogeneousComponent_eq_zero {n m : ℕ} {p : DiskPolynomial K}
    (h : VanishesBelow n p) (hn : m < n) : homogeneousComponent m p = 0 := by
  ext d
  by_cases hd : d.degree = m
  · simp [coeff_homogeneousComponent, hd, h d (hd ▸ hn)]
  · simp [coeff_homogeneousComponent, hd]

theorem vanishesBelow_of_homogeneous {n : ℕ} {p : DiskPolynomial K} (h : p.IsHomogeneous n) :
    VanishesBelow n p := fun _ hd ↦ h.coeff_eq_zero (ne_of_lt hd)

theorem VanishesBelow.sub {R : Type*} [CommRing R] {n : ℕ} {p q : DiskPolynomial R}
    (hp : VanishesBelow n p) (hq : VanishesBelow n q) : VanishesBelow n (p - q) := by
  intro d hd
  rw [coeff_sub, hp d hd, hq d hd, sub_self]

theorem VanishesBelow.mul_left {n : ℕ} {p : DiskPolynomial K}
    (hp : VanishesBelow n p) (s : DiskPolynomial K) : VanishesBelow n (s * p) := by
  simpa only [Nat.zero_add] using (vanishesBelow_zero s).mul hp

theorem homogeneousComponent_pderiv (n : ℕ) (p : DiskPolynomial K) (i : Fin 2) :
    homogeneousComponent n (pderiv i p) = pderiv i (homogeneousComponent (n + 1) p) := by
  ext d
  simp only [coeff_homogeneousComponent, coeff_pderiv, map_add, Finsupp.degree_single]
  by_cases hd : d.degree = n
  · simp [hd]
  · simp [hd]

theorem homogeneousComponent_mul_of_homogeneous {n k : ℕ} {p q : DiskPolynomial K}
    (hq : q.IsHomogeneous k) :
    homogeneousComponent (n + k) (p * q) = homogeneousComponent n p * q := by
  ext d
  by_cases hd : d.degree = n + k
  · rw [coeff_homogeneousComponent]
    simp only [hd, ↓reduceIte]
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ab hab
    by_cases hb : ab.2.degree = k
    · have hs := congrArg (Finsupp.degree (σ := Fin 2)) (Finset.mem_antidiagonal.mp hab)
      simp only [map_add, hd, hb] at hs
      have ha : ab.1.degree = n := by omega
      simp [coeff_homogeneousComponent, ha]
    · simp [hq.coeff_eq_zero hb]
  · simp [coeff_homogeneousComponent, hd, ((homogeneousComponent_isHomogeneous n p).mul hq).coeff_eq_zero hd]

theorem homogeneousComponent_mul_of_order {R : Type*} [CommRing R] {n : ℕ} {p q : DiskPolynomial R}
    (h : VanishesBelow n q) :
    homogeneousComponent n (p * q) = C (p.coeff 0) * homogeneousComponent n q := by
  have h₁ : VanishesBelow 1 (p - (C (p.coeff 0) : DiskPolynomial R)) := by
    intro d hd
    have hd₀ : d.degree = 0 := by omega
    have hz := (Finsupp.degree_eq_zero_iff d).mp hd₀
    subst d
    simp
  have hg := (h₁.mul h).homogeneousComponent_eq_zero (by omega : n < 1 + n)
  rw [sub_mul, map_sub, sub_eq_zero] at hg
  rwa [homogeneousComponent_C_mul] at hg

end GarrenBoozer.NearAxis
