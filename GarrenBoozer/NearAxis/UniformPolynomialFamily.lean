import GarrenBoozer.NearAxis.UniformAmplitude

/-! Packaging genuine finite transverse Taylor polynomials into one
polynomial whose coefficients are twice differentiable angular traces. -/

namespace GarrenBoozer.NearAxis

open Filter MvPolynomial Finsupp
open scoped Topology

noncomputable section

/-- A finite set containing every possible transverse support of degree
at most `n`, independent of the angle and family parameter. -/
def diskMonomialGrid (n : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).image fun ij => single 0 ij.1 + single 1 ij.2

theorem support_subset_diskMonomialGrid {R : Type*} [CommSemiring R] {p : DiskPolynomial R} {n : ℕ}
    (h : p.totalDegree ≤ n) : p.support ⊆ diskMonomialGrid n := by
  intro a ha
  have hd : a.degree ≤ n := by
    rw [Finsupp.degree_apply]
    exact (le_totalDegree ha).trans h
  have hs : a.degree = a 0+a 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  refine Finset.mem_image.mpr ⟨(a 0, a 1), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    rw [Finset.mem_range, Finset.mem_range]
    omega
  · ext i
    fin_cases i <;> simp [Finsupp.add_apply]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def uniformDiskPolynomial {δ : ℝ} (s : Finset (Fin 2 →₀ ℕ))
    (f : (Fin 2 →₀ ℕ) → uniformTraceFunctions (X := X) δ) :
    DiskPolynomial (uniformTraceFunctions (X := X) δ) :=
  ∑ a ∈ s, monomial a (f a)

theorem uniformDiskPolynomial_evaluation {δ t : ℝ} (x : X)
    {s : Finset (Fin 2 →₀ ℕ)} {f : (Fin 2 →₀ ℕ) → uniformTraceFunctions (X := X) δ}
    {p : DiskPolynomial ℂ} (hp : p.support ⊆ s)
    (h : ∀ a ∈ s, (f a).1 t x = p.coeff a) :
    MvPolynomial.map (parameterTraceEvaluation δ t x) (uniformDiskPolynomial s f) = p := by
  rw [uniformDiskPolynomial, map_sum]
  simp only [map_monomial]
  calc
    _ = ∑ a ∈ s, monomial a (p.coeff a) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact congrArg (monomial a) (h a ha)
    _ = ∑ a ∈ p.support, monomial a (p.coeff a) := by
      symm
      apply Finset.sum_subset hp
      intro a _ ha
      rw [MvPolynomial.notMem_support_iff.mp ha, monomial_zero]
    _ = p := p.as_sum.symm

theorem uniformDiskPolynomial_evaluation_of_degree {δ t : ℝ} (x : X) (n : ℕ)
    (f : (Fin 2 →₀ ℕ) → uniformTraceFunctions (X := X) δ)
    (p : DiskPolynomial ℂ) (hp : p.totalDegree ≤ n) (h : ∀ a, (f a).1 t x = p.coeff a) :
    MvPolynomial.map (parameterTraceEvaluation δ t x) (uniformDiskPolynomial (diskMonomialGrid n) f) = p :=
  uniformDiskPolynomial_evaluation x (support_subset_diskMonomialGrid hp) (fun a _ => h a)

end

end GarrenBoozer.NearAxis
