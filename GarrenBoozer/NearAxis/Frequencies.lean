import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max

namespace GarrenBoozer.NearAxis

/-- Among pairs of frequencies bounded above by `M`, only the pair of top frequencies
can contribute to the quadratic coefficient at `2M`. The indices may be negative. -/
theorem doubledFrequency_pair {M m n : Int} (hm : m ≤ M) (hn : n ≤ M)
    (hsum : m + n = 2 * M) : m = M ∧ n = M := by
  omega

open scoped BigOperators

/-- Finite convolution of two modes at `2M`, where both supports are bounded
above by `M` and contain `M`. The coefficient operation `mul` can encode any
bilinear pairing, including a vector-valued product. -/
theorem convolution_doubledFrequency {A B C : Type*} [AddCommMonoid C]
    {s t : Finset ℤ} {M : ℤ} (hsM : M ∈ s) (htM : M ∈ t)
    (hs : ∀ m ∈ s, m ≤ M) (ht : ∀ m ∈ t, m ≤ M)
    (a : ℤ → A) (b : ℤ → B) (mul : A → B → C) :
    (∑ mn ∈ s ×ˢ t, if mn.1 + mn.2 = 2 * M then mul (a mn.1) (b mn.2) else 0) =
      mul (a M) (b M) := by
  rw [Finset.sum_eq_single (M, M)]
  · simp only
    have h : M + M = 2 * M := by omega
    simp [h]
  · intro mn hmn hne
    have hmt := Finset.mem_product.mp hmn
    have hf : mn.1 + mn.2 ≠ 2 * M := by
      intro hsum
      obtain ⟨h₁, h₂⟩ := doubledFrequency_pair (hs _ hmt.1) (ht _ hmt.2) hsum
      exact hne (Prod.ext h₁ h₂)
    simp [hf]
  · exact fun h ↦ False.elim (h (Finset.mem_product.mpr ⟨hsM, htM⟩))

/-- A symmetric finite support containing a non-rigid mode has a largest
positive non-rigid mode. Rigid and axisymmetric modes may also be in `s`. -/
theorem exists_largest_nonRigid_frequency {s : Finset ℤ}
    (hsymm : ∀ n ∈ s, -n ∈ s) (h : ∃ n ∈ s, n ≤ -2 ∨ 2 ≤ n) :
    ∃ M ∈ s, 2 ≤ M ∧ ∀ n ∈ s, n ≤ M := by
  obtain ⟨n, hn, hnd⟩ := h
  have hs : s.Nonempty := ⟨n, hn⟩
  have hpos : ∃ k ∈ s, 2 ≤ k := by
    rcases hnd with hneg | hpos
    · exact ⟨-n, hsymm n hn, by omega⟩
    · exact ⟨n, hn, hpos⟩
  obtain ⟨k, hk, hk₂⟩ := hpos
  exact ⟨s.max' hs, s.max'_mem hs, hk₂.trans (s.le_max' _ hk), fun i hi ↦ s.le_max' i hi⟩

end GarrenBoozer.NearAxis
