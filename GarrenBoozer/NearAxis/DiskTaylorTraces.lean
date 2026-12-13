import GarrenBoozer.NearAxis.ToroidalTaylor
import GarrenBoozer.Foundations.CompactTraceChain

namespace GarrenBoozer.NearAxis

open MvPolynomial Set
open scoped BigOperators

private theorem contDiffOn_trace_finiteSum {T : ℝ} [Fact (0 < T)] {s : Set ℝ}
    {ι : Type*} (u : Finset ι) (F : ι → ℝ → C(AddCircle T,ℝ))
    (hF : ∀ i ∈ u, ContDiffOn ℝ 2 (F i) s) :
    ContDiffOn ℝ 2 (fun δ => ∑ i ∈ u, F i δ) s := by
  exact ContDiffOn.sum hF

/-- A Taylor coefficient is a finite linear combination of evaluations of
the actual spatial derivatives on transverse coordinate directions. This
preserves two parameter derivatives of compact angular traces. -/
theorem diskTaylorCoefficientTrace_of_derivativeTraces {T : ℝ} [Fact (0 < T)]
    {s : Set ℝ} {f : ℝ → ℝ → Transverse → ℝ} (n : ℕ) (a : Fin 2 →₀ ℕ)
    (h : ∀ k ≤ n, ∀ v : Fin k → Fin 2,
      ∃ A : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 A s ∧
        ∀ δ ∈ s, ∀ t : ℝ, A δ (t : AddCircle T) =
          iteratedFDeriv ℝ k (f δ t) 0 (fun j => Pi.single (v j) 1)) :
    ∃ A : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 A s ∧
      ∀ δ ∈ s, ∀ t : ℝ, A δ (t : AddCircle T) = (diskTaylor (f δ t) n).coeff a := by
  classical
  let D (k : ℕ) (v : Fin k → Fin 2) : ℝ → C(AddCircle T,ℝ) :=
    if hk : k ≤ n then (h k hk v).choose else 0
  have hD (k : ℕ) (hk : k ≤ n) (v : Fin k → Fin 2) :
      ContDiffOn ℝ 2 (D k v) s := by
    simpa only [D, dite_eq_left hk] using (h k hk v).choose_spec.1
  have hDeq (k : ℕ) (hk : k ≤ n) (v : Fin k → Fin 2) (δ : ℝ) (hδ : δ ∈ s) (t : ℝ) :
      D k v δ (t : AddCircle T) =
        iteratedFDeriv ℝ k (f δ t) 0 (fun j => Pi.single (v j) 1) := by
    simpa only [D, dite_eq_left hk] using (h k hk v).choose_spec.2 δ hδ t
  let c (k : ℕ) (v : Fin k → Fin 2) : ℝ :=
    (Nat.factorial k : ℝ)⁻¹ * ((∏ j : Fin k, X (v j)) : DiskPolynomial ℝ).coeff a
  let A (δ : ℝ) : C(AddCircle T,ℝ) :=
    ∑ k ∈ Finset.range (n+1), ∑ v : Fin k → Fin 2, c k v • D k v δ
  have hA : ContDiffOn ℝ 2 A s := by
    apply contDiffOn_trace_finiteSum
    intro k hk
    apply contDiffOn_trace_finiteSum
    intro v _
    exact (contDiffOn_const (c := c k v)).smul (hD k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) v)
  refine ⟨A,hA,?_⟩
  intro δ hδ t
  simp only [A, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [coeff_diskTaylor_formula]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  apply Finset.sum_congr rfl
  intro v _
  rw [hDeq k hkn v δ hδ t]
  simp only [c]
  ring

end GarrenBoozer.NearAxis
