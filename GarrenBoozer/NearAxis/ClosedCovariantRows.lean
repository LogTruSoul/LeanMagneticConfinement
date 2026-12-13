import GarrenBoozer.NearAxis.TriangularUniqueness
import Mathlib.Tactic.LinearCombination

/-! A homogeneous curl equation reconstructs the discarded longitudinal
gradient. For the cubic covariants this avoids any angular regularity
requirement on the genuine fourth-degree transverse Taylor coefficient. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Matrix

noncomputable section

variable {K : Type*} [CommRing K]

theorem JetEq.trans {n : ℕ} {p q r : DiskPolynomial K}
    (hp : JetEq n p q) (hq : JetEq n q r) : JetEq n p r :=
  fun j hj => (hp j hj).trans (hq j hj)

theorem jetEq_of_homogeneousComponents {n : ℕ} {p q : DiskPolynomial K}
    (h : ∀ j ≤ n, homogeneousComponent j p = homogeneousComponent j q) : JetEq n p q := by
  intro d hd
  simpa [coeff_homogeneousComponent] using
    congrArg (fun r : DiskPolynomial K => r.coeff d) (h d.degree hd)

theorem JetEq.homogeneous_eq {n j : ℕ} {p q : DiskPolynomial K}
    (h : JetEq n p q) (hj : j ≤ n) : homogeneousComponent j p = homogeneousComponent j q := by
  apply MvPolynomial.ext
  intro d
  by_cases hdeg : d.degree = j
  · subst j
    simpa [coeff_homogeneousComponent] using h d hj
  · simp [coeff_homogeneousComponent, hdeg]

theorem DiskJetData.rawMetric_ignoreHigher {n : ℕ} (q r : DiskJetData K)
    (hr : r.VanishesBelow (n+1)) (L κ τ : K) (pitch rhs : DiskPolynomial K) :
    JetEq n ((q+r).rawMetric L κ τ pitch rhs) (q.rawMetric L κ τ pitch rhs) := by
  let D := q.fieldLine L κ τ pitch
  let A := r.fieldLineChange L κ τ pitch
  have hA : ∀ i, NearAxis.VanishesBelow (n+1) (A i) := hr.fieldLineChange L κ τ pitch
  have h₁ := dot_vanishesBelow (fun i => vanishesBelow_zero (D i)) hA
  have h₂ := dot_vanishesBelow hA (fun i => vanishesBelow_zero ((D+A) i))
  have he : (q+r).rawMetric L κ τ pitch rhs-q.rawMetric L κ τ pitch rhs =
      D ⬝ᵥ A + A ⬝ᵥ (D+A) := by
    simp [DiskJetData.rawMetric, DiskJetData.fieldLine_add, D, A, dotProduct, Fin.sum_univ_three]
    ring
  intro d hd
  have h : NearAxis.VanishesBelow (n+1) (D ⬝ᵥ A+A ⬝ᵥ (D+A)) :=
    (by simpa using h₁ : NearAxis.VanishesBelow (n+1) (D ⬝ᵥ A)).add (by simpa using h₂)
  have hz := h d (by omega)
  rw [← he, coeff_sub] at hz
  exact sub_eq_zero.mp hz

private theorem cross_vanishesBelow_right {n : ℕ} {D A : ShapeVector K}
    (h : ∀ i, VanishesBelow n (A i)) (j : Fin 3) :
    VanishesBelow n ((D ⨯₃ A) j) := by
  fin_cases j <;> simp only [cross_apply]
  · exact ((h 2).mul_left _).sub ((h 1).mul_left _)
  · exact ((h 0).mul_left _).sub ((h 2).mul_left _)
  · exact ((h 1).mul_left _).sub ((h 0).mul_left _)

private theorem cross_vanishesBelow_left {n : ℕ} {D A : ShapeVector K}
    (h : ∀ i, VanishesBelow n (A i)) (j : Fin 3) :
    VanishesBelow n ((A ⨯₃ D) j) := by
  fin_cases j <;> simp only [cross_apply]
  · exact (by simpa [mul_comm] using (h 1).mul_left (D 2) : VanishesBelow n (A 1*D 2)).sub
      (by simpa [mul_comm] using (h 2).mul_left (D 1))
  · exact (by simpa [mul_comm] using (h 2).mul_left (D 0) : VanishesBelow n (A 2*D 0)).sub
      (by simpa [mul_comm] using (h 0).mul_left (D 2))
  · exact (by simpa [mul_comm] using (h 0).mul_left (D 1) : VanishesBelow n (A 0*D 1)).sub
      (by simpa [mul_comm] using (h 1).mul_left (D 0))

theorem DiskJetData.rawJacobian_ignoreHigher {n : ℕ} (q r : DiskJetData K)
    (hr : r.VanishesBelow (n+2)) (L κ τ : K) (rhs : DiskPolynomial K) :
    JetEq n ((q+r).rawJacobian L κ τ rhs) (q.rawJacobian L κ τ rhs) := by
  let U := q.partial 0
  let V := q.partial 1
  let T := q.toroidalTangent L κ τ
  let A := r.partial 0
  let B := r.partial 1
  let P := r.toroidalChange L κ τ
  have hA : ∀ i, NearAxis.VanishesBelow (n+1) (A i) := fun i => (hr i).1.pderiv 0
  have hB : ∀ i, NearAxis.VanishesBelow (n+1) (B i) := fun i => (hr i).1.pderiv 1
  have hP := (hr.mono (by omega : n+1 ≤ n+2)).toroidalChange L κ τ
  let Δ := U ⨯₃ B + A ⨯₃ (V+B)
  have hΔ : ∀ i, NearAxis.VanishesBelow (n+1) (Δ i) := fun i =>
    (cross_vanishesBelow_right hB i).add (cross_vanishesBelow_left hA i)
  have he : (q+r).rawJacobian L κ τ rhs - q.rawJacobian L κ τ rhs =
      (U ⨯₃ V) ⬝ᵥ P + Δ ⬝ᵥ (T+P) := by
    simp [DiskJetData.rawJacobian, DiskJetData.partial_add, DiskJetData.toroidalTangent_add,
      U, V, T, A, B, P, Δ, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  have h₁ := dot_vanishesBelow (fun i => vanishesBelow_zero ((U ⨯₃ V) i)) hP
  have h₂ := dot_vanishesBelow hΔ (fun i => vanishesBelow_zero ((T+P) i))
  have h : NearAxis.VanishesBelow (n+1) ((U ⨯₃ V) ⬝ᵥ P+Δ ⬝ᵥ (T+P)) :=
    (by simpa using h₁ : NearAxis.VanishesBelow (n+1) ((U ⨯₃ V) ⬝ᵥ P)).add (by simpa using h₂)
  intro d hd
  have hz := h d (by omega)
  rw [← he, coeff_sub] at hz
  exact sub_eq_zero.mp hz

theorem DiskJetData.rawCovariant_ignoreHigher {n : ℕ} (q r : DiskJetData K)
    (hq : q.VanishesBelow 1) (hr : r.VanishesBelow (n+2)) (L κ τ : K)
    (pitch rhs : DiskPolynomial K) (i : Fin 2) :
    JetEq n ((q+r).rawCovariant L κ τ pitch rhs i) (q.rawCovariant L κ τ pitch rhs i) := by
  apply jetEq_of_homogeneousComponents
  intro j hj
  have hj' : j+1 ≤ n+2 := by omega
  have hz : homogeneousComponent (j+1) (r.shape 2) = 0 :=
    (hr 2).1.homogeneousComponent_eq_zero (by omega)
  rw [DiskJetData.rawCovariant_update hq (hr.mono hj'), hz, map_zero, mul_zero, add_zero]

theorem homogeneousClosedCovariant_primitive {n : ℕ} {A B : DiskPolynomial K}
    (hA : A.IsHomogeneous n) (hB : B.IsHomogeneous n) (hCurl : transverseCurl A B = 0)
    (L inv : K) (hInv : ((n+1 : ℕ) : K)*L*inv = 1) :
    let Z := -(uPoly*A+vPoly*B)*C inv
    Z.IsHomogeneous (n+1) ∧ A+C L*pderiv 0 Z = 0 ∧ B+C L*pderiv 1 Z = 0 := by
  intro Z
  have hCross : pderiv 0 B = pderiv 1 A := sub_eq_zero.mp hCurl
  have hE_A := hA.sum_X_mul_pderiv
  have hE_B := hB.sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, nsmul_eq_mul] at hE_A hE_B
  have hCoA : pderiv 0 (uPoly*A+vPoly*B) = ((n+1 : ℕ) : DiskPolynomial K)*A := by
    rw [map_add, Derivation.leibniz, Derivation.leibniz, hCross]
    norm_num [uPoly, vPoly, pderiv_X, smul_eq_mul, Nat.cast_succ]
    linear_combination hE_A
  have hCoB : pderiv 1 (uPoly*A+vPoly*B) = ((n+1 : ℕ) : DiskPolynomial K)*B := by
    rw [map_add, Derivation.leibniz, Derivation.leibniz, ← hCross]
    norm_num [uPoly, vPoly, pderiv_X, smul_eq_mul, Nat.cast_succ]
    linear_combination hE_B
  have hscalar : ((n+1 : ℕ) : DiskPolynomial K)*C L*C inv = 1 := by
    simpa only [map_mul, map_natCast, map_one] using congrArg C hInv
  have hZ (j : Fin 2) :
      pderiv j Z = -(pderiv j (uPoly*A+vPoly*B))*C inv := by
    change pderiv j (-(uPoly*A+vPoly*B)*C inv) = _
    rw [Derivation.leibniz, pderiv_C, map_neg]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · change (-(uPoly*A+vPoly*B)*C inv).IsHomogeneous (n+1)
    rw [mul_comm]
    apply IsHomogeneous.C_mul
    apply IsHomogeneous.neg
    rw [Nat.add_comm]
    exact ((isHomogeneous_X _ _).mul hA).add ((isHomogeneous_X _ _).mul hB)
  · rw [hZ, hCoA]
    linear_combination -A*hscalar
  · rw [hZ, hCoB]
    linear_combination -B*hscalar

theorem DiskJetData.completeCovariantRows_of_curl {n : ℕ} (q : DiskJetData K)
    (hq : q.VanishesBelow 1) (L κ τ inv : K)
    (pitch rhsA rhsC : DiskPolynomial K) (D : DiskPolynomial K → DiskPolynomial K)
    (hD : ∀ p, p.IsHomogeneous (n+1) → (D p).IsHomogeneous (n+1))
    (hInv : ((n+1 : ℕ) : K)*L*inv = 1)
    (hCurl : transverseCurl (homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0))
      (homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1)) = 0) :
    ∃ Z : DiskPolynomial K, Z.IsHomogeneous (n+1) ∧
      (singleShapeTerm D 2 Z).VanishesBelow (n+1) ∧
      homogeneousComponent n ((q+singleShapeTerm D 2 Z).rawCovariant L κ τ pitch rhsA 0) = 0 ∧
      homogeneousComponent n ((q+singleShapeTerm D 2 Z).rawCovariant L κ τ pitch rhsC 1) = 0 := by
  let A := homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0)
  let B := homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1)
  let Z := -(uPoly*A+vPoly*B)*C inv
  obtain ⟨hZ, hA, hB⟩ := homogeneousClosedCovariant_primitive
    (A := A) (B := B) (homogeneousComponent_isHomogeneous _ _)
    (homogeneousComponent_isHomogeneous _ _) hCurl L inv hInv
  change Z.IsHomogeneous (n+1) at hZ
  let r := singleShapeTerm D 2 Z
  have hr : r.VanishesBelow (n+1) := by
    intro j
    by_cases hj : j = 2
    · subst j
      exact ⟨by simpa [r, singleShapeTerm] using vanishesBelow_of_homogeneous hZ,
        by simpa [r, singleShapeTerm] using vanishesBelow_of_homogeneous (hD Z hZ)⟩
    · simp [r, singleShapeTerm, Pi.single_eq_of_ne hj, VanishesBelow.zero]
  have hZr : homogeneousComponent (n+1) (r.shape 2) = Z := by
    simpa [r, singleShapeTerm] using homogeneousComponent_eq_self hZ
  refine ⟨Z, hZ, hr, ?_, ?_⟩
  · rw [DiskJetData.rawCovariant_update hq hr, hZr]
    exact hA
  · rw [DiskJetData.rawCovariant_update hq hr, hZr]
    exact hB

theorem DiskJetData.completeCubicGeometricRows (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (L κ τ inv : K) (pitch U V S J : DiskPolynomial K)
    (D : DiskPolynomial K → DiskPolynomial K)
    (hD : ∀ p, p.IsHomogeneous 4 → (D p).IsHomogeneous 4)
    (hInv : ((4 : ℕ) : K)*L*inv = 1)
    (hA : JetEq 2 (q.rawCovariant L κ τ pitch U 0) 0)
    (hC : JetEq 2 (q.rawCovariant L κ τ pitch V 1) 0)
    (hS : JetEq 3 (q.rawMetric L κ τ pitch S) 0)
    (hJ : JetEq 2 (q.rawJacobian L κ τ J) 0)
    (hCurl : transverseCurl (homogeneousComponent 3 (q.rawCovariant L κ τ pitch U 0))
      (homogeneousComponent 3 (q.rawCovariant L κ τ pitch V 1)) = 0) :
    ∃ Z : DiskPolynomial K, Z.IsHomogeneous 4 ∧
      let r := singleShapeTerm D 2 Z
      let s := q+r
      r.VanishesBelow 4 ∧ JetEq 3 (s.rawCovariant L κ τ pitch U 0) 0 ∧
        JetEq 3 (s.rawCovariant L κ τ pitch V 1) 0 ∧
        JetEq 3 (s.rawMetric L κ τ pitch S) 0 ∧ JetEq 2 (s.rawJacobian L κ τ J) 0 := by
  obtain ⟨Z, hZ, hr, hA₃, hC₃⟩ := q.completeCovariantRows_of_curl hq L κ τ inv pitch U V D hD hInv hCurl
  let r := singleShapeTerm D 2 Z
  have hA₂ := (q.rawCovariant_ignoreHigher r hq hr L κ τ pitch U 0).trans hA
  have hC₂ := (q.rawCovariant_ignoreHigher r hq hr L κ τ pitch V 1).trans hC
  have complete (p : DiskPolynomial K) (hLow : JetEq 2 p 0)
      (hTop : homogeneousComponent 3 p = 0) : JetEq 3 p 0 := by
    apply jetEq_of_homogeneousComponents
    intro j hj
    by_cases he : j = 3
    · subst j
      simpa using hTop
    · exact hLow.homogeneous_eq (by omega)
  exact ⟨Z, hZ, hr, complete _ hA₂ hA₃, complete _ hC₂ hC₃,
    (q.rawMetric_ignoreHigher r hr L κ τ pitch S).trans hS,
    (q.rawJacobian_ignoreHigher r hr L κ τ J).trans hJ⟩

end

end GarrenBoozer.NearAxis
