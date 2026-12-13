import GarrenBoozer.NearAxis.DiskTaylor
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Extracting polynomial consequences from identities on the punctured disk.
Raywise Peano remainders also apply to the regularized flux quotients, whose
pointwise expressions need not be `C³` on a neighborhood of the axis. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Asymptotics Filter Set
open scoped Topology BigOperators

def DiskPeano (n : ℕ) (f : Transverse → ℝ) (p : DiskPolynomial ℝ) : Prop :=
  p.totalDegree ≤ n ∧ ∀ w : Transverse, w ≠ 0 →
    (fun r : ℝ ↦ f (r • w) - eval (r • w) p) =o[𝓝[>] (0 : ℝ)] fun r ↦ r ^ n

theorem diskPeano_diskTaylor {f : Transverse → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) :
    DiskPeano n f (diskTaylor f n) :=
  ⟨diskTaylor_totalDegree f n, fun w _ ↦ diskTaylor_littleO_of_contDiffAt hf w⟩

private theorem truncate_eq_self {n : ℕ} {p : DiskPolynomial ℝ} (hp : p.totalDegree ≤ n) :
    truncate n p = p := by
  ext d
  by_cases hd : d.degree ≤ n
  · simp [coeff_truncate, hd]
  · simpa [coeff_truncate, hd] using
      (coeff_eq_zero_of_totalDegree_lt (f := p) (d := d) (hp.trans_lt (lt_of_not_ge hd))).symm

private noncomputable def rayPolynomial (n : ℕ) (p : DiskPolynomial ℝ) (w : Transverse) :
    Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (eval w (homogeneousComponent k p))

private theorem rayPolynomial_natDegree (n : ℕ) (p : DiskPolynomial ℝ) (w : Transverse) :
    (rayPolynomial n p w).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem eval_rayPolynomial {n : ℕ} {p : DiskPolynomial ℝ} (hp : p.totalDegree ≤ n)
    (w : Transverse) (r : ℝ) :
    (rayPolynomial n p w).eval r = eval (r • w) p := by
  calc
    _ = ∑ k ∈ Finset.range (n + 1), eval (r • w) (homogeneousComponent k p) := by
      simp only [rayPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      apply Finset.sum_congr rfl
      intro k _
      rw [(homogeneousComponent_isHomogeneous k p).eval_smul]
      simp [mul_comm]
    _ = eval (r • w) (truncate n p) := by rw [truncate, map_sum]
    _ = _ := by rw [truncate_eq_self hp]

theorem continuous_eval_diskRay (p : DiskPolynomial ℝ) (w : Transverse) :
    Continuous (fun r : ℝ => eval (r • w) p) := by
  simpa only [eval_rayPolynomial le_rfl w] using (rayPolynomial p.totalDegree p w).continuous

/-- If a residual vanishes off the axis, all coefficients of a finite Peano
expansion are zero. The hypothesis checks only rays with nonzero direction. -/
theorem DiskPeano.eq_zero_of_vanishing {n : ℕ} {f : Transverse → ℝ} {p : DiskPolynomial ℝ}
    (h : DiskPeano n f p) (hz : ∀ w : Transverse, w ≠ 0 →
      (fun r : ℝ ↦ f (r • w)) =ᶠ[𝓝[>] (0 : ℝ)] 0) : p = 0 := by
  apply MvPolynomial.funext_set (fun _ : Fin 2 ↦ Ioi (0 : ℝ)) (fun _ ↦ Ioi_infinite _)
  intro w hw
  have hw₀ : w ≠ 0 := by
    intro hzero
    have hpos := hw 0 (mem_univ _)
    simp [hzero] at hpos
  have hrem : (fun r : ℝ ↦ f (r • w) - (rayPolynomial n p w).eval r)
      =o[𝓝[>] (0 : ℝ)] fun r ↦ r ^ n :=
    (h.2 w hw₀).congr_left (fun r ↦ by rw [eval_rayPolynomial h.1])
  have h₀ := polynomial_eq_zero_of_vanishing_radial_residual (rayPolynomial_natDegree n p w) hrem (hz w hw₀)
  have h₁ := congrArg (Polynomial.eval 1) h₀
  simpa only [eval_rayPolynomial h.1, one_smul, Polynomial.eval_zero, map_zero] using h₁

theorem DiskPeano.sub {n : ℕ} {f g : Transverse → ℝ} {p q : DiskPolynomial ℝ}
    (hf : DiskPeano n f p) (hg : DiskPeano n g q) : DiskPeano n (f - g) (p - q) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), ?_⟩
  intro w hw
  refine ((hf.2 w hw).sub (hg.2 w hw)).congr_left (fun r ↦ ?_)
  simp only [Pi.sub_apply, map_sub]
  ring

theorem DiskPeano.add {n : ℕ} {f g : Transverse → ℝ} {p q : DiskPolynomial ℝ}
    (hf : DiskPeano n f p) (hg : DiskPeano n g q) : DiskPeano n (f + g) (p + q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le hf.1 hg.1), ?_⟩
  intro w hw
  refine ((hf.2 w hw).add (hg.2 w hw)).congr_left (fun r ↦ ?_)
  simp only [Pi.add_apply, map_add]
  ring

private theorem truncate_remainder_littleO (n : ℕ) (p : DiskPolynomial ℝ) (w : Transverse) :
    (fun r : ℝ ↦ eval (r • w) p - eval (r • w) (truncate n p))
      =o[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ n) := by
  let q := p - truncate n p
  have hq (i : ℕ) (hi : i ≤ n) : homogeneousComponent i q = 0 := by
    ext d
    by_cases hd : d.degree = i
    · simp [coeff_homogeneousComponent, q, coeff_truncate, hd, hi]
    · simp [coeff_homogeneousComponent, hd]
  have hsum := sum_homogeneousComponent q
  have hterms (i : ℕ) (_ : i ∈ Finset.range (q.totalDegree + 1)) :
      (fun r : ℝ ↦ eval (r • w) (homogeneousComponent i q))
        =o[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ n) := by
    by_cases hi : i ≤ n
    · simp [hq i hi]
    · have hpow := (isLittleO_pow_pow (𝕜 := ℝ) (lt_of_not_ge hi)).mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      refine (hpow.const_mul_left (eval w (homogeneousComponent i q))).congr_left (fun r ↦ ?_)
      rw [(homogeneousComponent_isHomogeneous i q).eval_smul]
      simp [mul_comm]
  refine (IsLittleO.sum hterms).congr_left (fun r ↦ ?_)
  rw [Finset.sum_apply]
  calc
    _ = eval (r • w) (∑ i ∈ Finset.range (q.totalDegree + 1), homogeneousComponent i q) := by
      rw [map_sum]
    _ = eval (r • w) q := by rw [hsum]
    _ = _ := map_sub _ _ _

private theorem eval_ray_bigO_one (p : DiskPolynomial ℝ) (w : Transverse) :
    (fun r : ℝ ↦ eval (r • w) p) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  have hcont := Polynomial.continuous (rayPolynomial p.totalDegree p w)
  have hlim := hcont.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)
  refine (hlim.isBigO_one ℝ).congr_left (fun r ↦ ?_)
  exact eval_rayPolynomial le_rfl w r

/-- Polynomial evaluation gives a raywise expansion at every finite order. -/
theorem diskPeano_eval (n : ℕ) (p : DiskPolynomial ℝ) :
    DiskPeano n (fun w ↦ eval w p) (truncate n p) :=
  ⟨truncate_totalDegree_le n p, fun w _ ↦ truncate_remainder_littleO n p w⟩

theorem DiskPeano.mul {n : ℕ} {f g : Transverse → ℝ} {p q : DiskPolynomial ℝ}
    (hf : DiskPeano n f p) (hg : DiskPeano n g q) : DiskPeano n (f * g) (truncate n (p * q)) := by
  refine ⟨truncate_totalDegree_le _ _, ?_⟩
  intro w hw
  have hpB := eval_ray_bigO_one p w
  have hqB := eval_ray_bigO_one q w
  have hpowB : (fun r : ℝ ↦ r ^ n) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    cases n with
    | zero =>
      simpa only [pow_zero] using (isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ)))
    | succ n =>
      have h := (isLittleO_pow_pow (𝕜 := ℝ) (m := 0) (Nat.succ_pos n)).isBigO.mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa using h
  have hgB : (fun r : ℝ ↦ g (r • w)) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    refine (((hg.2 w hw).isBigO.trans hpowB).add hqB).congr_left (fun r ↦ ?_)
    simp
  have hLeft := ((hf.2 w hw).mul_isBigO hgB).congr_right (fun _ ↦ mul_one _)
  have hRight := (hpB.mul_isLittleO (hg.2 w hw)).congr_right (fun _ ↦ one_mul _)
  refine ((hLeft.add hRight).add (truncate_remainder_littleO n (p * q) w)).congr_left (fun r ↦ ?_)
  simp only [Pi.mul_apply, map_mul]
  ring

theorem DiskPeano.unique {n : ℕ} {f : Transverse → ℝ} {p q : DiskPolynomial ℝ}
    (hp : DiskPeano n f p) (hq : DiskPeano n f q) : p = q := by
  exact sub_eq_zero.mp ((hp.sub hq).eq_zero_of_vanishing (fun _ _ ↦ Eventually.of_forall (by simp)))

/-- Vanishing finite jets can be differentiated with respect to the family
parameter. For the coefficient of `δ²`, the `k = 2` derivative is divided by `2`. -/
theorem diskPeano_parameterVariation_eq_zero {n : ℕ} {f : ℝ → Transverse → ℝ}
    {p : ℝ → DiskPolynomial ℝ}
    (hf : ∀ᶠ δ in 𝓝 (0 : ℝ), DiskPeano n (f δ) (p δ) ∧
      ∀ w : Transverse, w ≠ 0 → (fun r : ℝ ↦ f δ (r • w)) =ᶠ[𝓝[>] (0 : ℝ)] 0)
    (k : ℕ) (d : Fin 2 →₀ ℕ) : iteratedDeriv k (fun δ ↦ (p δ).coeff d) 0 = 0 := by
  have hz : (fun δ ↦ (p δ).coeff d) =ᶠ[𝓝 (0 : ℝ)] 0 := hf.mono (by
    intro δ hδ
    show (p δ).coeff d = 0
    simp [hδ.1.eq_zero_of_vanishing hδ.2])
  simpa using hz.iteratedDeriv_eq k

end GarrenBoozer.NearAxis
