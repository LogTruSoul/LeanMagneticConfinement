import GarrenBoozer.NearAxis.RadialTaylor
import GarrenBoozer.NearAxis.TransverseJet
import Mathlib.Algebra.MvPolynomial.Funext

/-! The polynomial of transverse Taylor coefficients of a local `C^n` function
and its relation to actual expansions along rays. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Asymptotics Filter Set
open scoped BigOperators Topology Nat

abbrev Transverse := Fin 2 → ℝ

noncomputable def multilinearDiagonalPolynomial (k : ℕ)
    (A : Transverse [×k]→L[ℝ] ℝ) : DiskPolynomial ℝ :=
  ∑ idx : Fin k → Fin 2, C (A (fun j ↦ Pi.single (idx j) 1)) * ∏ j, X (idx j)

theorem multilinearDiagonalPolynomial_homogeneous (k : ℕ) (A : Transverse [×k]→L[ℝ] ℝ) :
    (multilinearDiagonalPolynomial k A).IsHomogeneous k := by
  apply IsHomogeneous.sum
  intro idx _
  have h : (∏ j : Fin k, X (idx j) : DiskPolynomial ℝ).IsHomogeneous k := by
    simpa using IsHomogeneous.prod Finset.univ (fun j ↦ X (idx j) : Fin k → DiskPolynomial ℝ)
      (fun _ ↦ 1) (fun j _ ↦ isHomogeneous_X _ _)
  exact h.C_mul _

theorem eval_multilinearDiagonalPolynomial (k : ℕ) (A : Transverse [×k]→L[ℝ] ℝ) (w : Transverse) :
    eval w (multilinearDiagonalPolynomial k A) = A (fun _ ↦ w) := by
  classical
  have hw : w = ∑ i : Fin 2, w i • Pi.single i 1 := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  have hargs : (fun _ : Fin k ↦ w) = (fun _ : Fin k ↦ ∑ i : Fin 2, w i • Pi.single i 1) :=
    congrArg (fun v : Transverse ↦ fun _ : Fin k ↦ v) hw
  rw [hargs, A.map_sum]
  simp only [multilinearDiagonalPolynomial, map_sum, map_mul, map_prod, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro idx _
  rw [A.map_smul_univ, smul_eq_mul, mul_comm]

/-- The genuine finite transverse Taylor polynomial about the axis point `0`. -/
noncomputable def diskTaylor (f : Transverse → ℝ) (n : ℕ) : DiskPolynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1), C ((k ! : ℝ)⁻¹) *
    multilinearDiagonalPolynomial k (iteratedFDeriv ℝ k f 0)

theorem diskTaylor_totalDegree (f : Transverse → ℝ) (n : ℕ) : (diskTaylor f n).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro k hk
  exact ((multilinearDiagonalPolynomial_homogeneous k _).C_mul _).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Truncating a genuine higher-order Taylor polynomial recovers
the lower-order polynomial with its original coefficients. -/
theorem truncate_diskTaylor (f : Transverse → ℝ) {m n : ℕ} (hm : m ≤ n) :
    truncate m (diskTaylor f n) = diskTaylor f m := by
  classical
  ext a
  rw [coeff_truncate]
  by_cases ha : a.degree ≤ m
  · rw [ite_eq_left ha]
    simp only [diskTaylor, coeff_sum]
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
    intro k _ hk
    have hk' : m < k := by simpa [Finset.mem_range] using hk
    exact ((multilinearDiagonalPolynomial_homogeneous k _).C_mul _).coeff_eq_zero
      (ne_of_lt (ha.trans_lt hk'))
  · rw [ite_eq_right ha]
    exact (coeff_eq_zero_of_totalDegree_lt
      ((diskTaylor_totalDegree f m).trans_lt (Nat.lt_of_not_ge ha))).symm

theorem diskTaylor_coeff_zero (f : Transverse → ℝ) (n : ℕ) :
    (diskTaylor f n).coeff 0 = f 0 := by
  unfold diskTaylor
  rw [coeff_sum, Finset.sum_eq_single 0]
  · simp [multilinearDiagonalPolynomial]
  · intro k _ hk
    have hg := (multilinearDiagonalPolynomial_homogeneous k (iteratedFDeriv ℝ k f 0)).C_mul
      ((k ! : ℝ)⁻¹)
    exact hg.coeff_eq_zero (by simpa using Ne.symm hk)
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.succ_pos n))).elim

theorem iteratedDeriv_diskRay {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Transverse → V) (w : Transverse) (k : ℕ)
    (hf : ContDiffAt ℝ k f 0) :
    iteratedDeriv k (fun r : ℝ ↦ f (r • w)) 0 = iteratedFDeriv ℝ k f 0 (fun _ ↦ w) := by
  let L : ℝ →L[ℝ] Transverse := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hg : ContDiffAt ℝ k (f ∘ L) 0 := by
    apply ContDiffAt.comp _ _ L.contDiff.contDiffAt
    simpa using hf
  obtain ⟨U, hU, hUf⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let Uball := Metric.ball (0 : Transverse) ε
  have hV : IsOpen Uball := Metric.isOpen_ball
  have hV₀ : L 0 ∈ Uball := by rw [map_zero]; exact Metric.mem_ball_self hε
  have hPre : UniqueDiffOn ℝ (L ⁻¹' Uball) := (hV.preimage L.continuous).uniqueDiffOn
  have hcmp := L.iteratedFDerivWithin_comp_right (hUf.mono hball) hV.uniqueDiffOn hPre hV₀
    (le_rfl : (k : WithTop ℕ∞) ≤ k)
  have hF : ContDiffAt ℝ k f (L 0) := by simpa using hf
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hPre hg hV₀,
    iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn hF hV₀, map_zero] at hcmp
  have h := congrArg (fun A : ℝ [×k]→L[ℝ] V ↦ A (fun _ ↦ 1)) hcmp
  simpa [iteratedDeriv_eq_iteratedFDeriv, Function.comp_def, L] using h

theorem diskTaylor_littleO_of_contDiffAt {f : Transverse → ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f 0) (w : Transverse) :
    (fun r : ℝ ↦ f (r • w) - eval (r • w) (diskTaylor f n))
      =o[𝓝[>] (0 : ℝ)] fun r ↦ r ^ n := by
  let L : ℝ →L[ℝ] Transverse := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hg : ContDiffAt ℝ n (f ∘ L) 0 := by
    apply ContDiffAt.comp _ _ L.contDiff.contDiffAt
    simpa using hf
  have hRay : ContDiffAt ℝ n (fun r : ℝ ↦ f (r • w)) 0 := hg
  refine (radialTaylor_littleO_of_contDiffAt hRay).congr (fun r ↦ ?_) (fun _ ↦ rfl)
  simp only [diskTaylor, map_sum, map_mul, eval_C]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkR : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hkN
  rw [iteratedDeriv_diskRay f w k (hf.of_le hkR),
    (multilinearDiagonalPolynomial_homogeneous k _).eval_smul,
    eval_multilinearDiagonalPolynomial]
  simp only [smul_eq_mul]
  ac_rfl

end GarrenBoozer.NearAxis
