import GarrenBoozer.NearAxis.ClosureCoefficients
import GarrenBoozer.NearAxis.JetOrder
import Mathlib.Tactic.IntervalCases

namespace GarrenBoozer.NearAxis

open MvPolynomial

/-- The six exact coefficients of a polynomial through quadratic
transverse order in the manuscript's disk monomial convention. -/
theorem quadraticDisk_expansion {K : Type*} [CommRing K]
    (p : DiskPolynomial K) (hp : p.totalDegree ≤ 2) :
    p = C (transverseCoefficient p 0 0) +
      (C (transverseCoefficient p 1 0)*uPoly+C (transverseCoefficient p 0 1)*vPoly) +
      (C (transverseCoefficient p 2 0)*uPoly^2+C (transverseCoefficient p 1 1)*uPoly*vPoly+
        C (transverseCoefficient p 0 2)*vPoly^2) := by
  classical
  let S : Finset (Fin 2 →₀ ℕ) :=
    {0, Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 0 2,
      Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2}
  have hS : p.support ⊆ S := by
    intro k hk
    have hk₂ : k.degree ≤ 2 := (le_totalDegree hk).trans hp
    have hk01 : k 0+k 1 ≤ 2 := by
      simpa [Finsupp.degree_eq_sum,Fin.sum_univ_two] using hk₂
    have he : k = Finsupp.single 0 (k 0) + Finsupp.single 1 (k 1) := by
      ext i
      fin_cases i <;> simp
    have hk0 : k 0 ≤ 2 := by omega
    have hk1 : k 1 ≤ 2 := by omega
    interval_cases h₀ : k 0 <;> interval_cases h₁ : k 1 <;> simp_all [S]
  have hTotal : p = ∑ a ∈ S, monomial a (p.coeff a) := by
    rw [← Finset.sum_subset hS (fun a hA hnot => by
      rw [notMem_support_iff.mp hnot, monomial_zero])]
    exact p.as_sum
  calc
    p = ∑ a ∈ S, monomial a (p.coeff a) := hTotal
    _ = _ := by
      simp only [transverseCoefficient,uPoly,vPoly,pow_two,X,C_apply,monomial_mul_monomial,
        Finsupp.single_zero,mul_one,add_zero,zero_add,← Finsupp.single_add,Nat.reduceAdd]
      simp [S,Finset.sum_insert,Finsupp.ext_iff,Fin.forall_fin_two,Finsupp.single_apply]
      abel

end GarrenBoozer.NearAxis
