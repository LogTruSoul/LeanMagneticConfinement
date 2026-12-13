import GarrenBoozer.NearAxis.ActualAmplitude
import GarrenBoozer.NearAxis.FrenetPolynomialRows

/-! The raw polynomial Boozer equations commute with applying the
second-order parameter variation to their scalar coefficients. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Matrix Filter
open scoped Topology

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

def DiskJetData.map (f : R →+* S) (q : DiskJetData R) : DiskJetData S :=
  ⟨fun i => MvPolynomial.map f (q.shape i), fun i => MvPolynomial.map f (q.toroidal i)⟩

theorem DiskJetData.coeff_map_partial (f : R →+* S) (q : DiskJetData R)
    (i : Fin 2) (j : Fin 3) (a : Fin 2 →₀ ℕ) :
    ((q.map f).partial i j).coeff a = f ((q.partial i j).coeff a) := by
  simp only [DiskJetData.partial, DiskJetData.map, pderiv_map, coeff_map]

private theorem map_fieldLine (f : R →+* S) (q : DiskJetData R) (L κ τ : R)
    (p : DiskPolynomial R) (i : Fin 3) :
    MvPolynomial.map f (q.fieldLine L κ τ p i) =
      (q.map f).fieldLine (f L) (f κ) (f τ) (MvPolynomial.map f p) i := by
  fin_cases i <;> simp [DiskJetData.fieldLine, DiskJetData.fieldLineChange, DiskJetData.toroidalChange,
    DiskJetData.map, DiskJetData.partial, pderiv_map, uPoly, vPoly]

private theorem map_toroidalTangent (f : R →+* S) (q : DiskJetData R) (L κ τ : R) (i : Fin 3) :
    MvPolynomial.map f (q.toroidalTangent L κ τ i) = (q.map f).toroidalTangent (f L) (f κ) (f τ) i := by
  fin_cases i <;> simp [DiskJetData.toroidalTangent, DiskJetData.toroidalChange, DiskJetData.map]

@[simp] theorem DiskJetData.map_rawCovariant (f : R →+* S) (q : DiskJetData R) (L κ τ : R)
    (p rhs : DiskPolynomial R) (j : Fin 2) :
    MvPolynomial.map f (q.rawCovariant L κ τ p rhs j) =
      (q.map f).rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhs) j := by
  simp [DiskJetData.rawCovariant, dotProduct, map_sum, map_fieldLine,
    DiskJetData.partial, DiskJetData.map, pderiv_map]

@[simp] theorem DiskJetData.map_rawMetric (f : R →+* S) (q : DiskJetData R) (L κ τ : R)
    (p rhs : DiskPolynomial R) :
    MvPolynomial.map f (q.rawMetric L κ τ p rhs) =
      (q.map f).rawMetric (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhs) := by
  simp [DiskJetData.rawMetric, dotProduct, map_sum, map_fieldLine]

@[simp] theorem DiskJetData.map_rawJacobian (f : R →+* S) (q : DiskJetData R) (L κ τ : R)
    (rhs : DiskPolynomial R) :
    MvPolynomial.map f (q.rawJacobian L κ τ rhs) =
      (q.map f).rawJacobian (f L) (f κ) (f τ) (MvPolynomial.map f rhs) := by
  simp [DiskJetData.rawJacobian, dotProduct, Fin.sum_univ_three, cross_apply,
    map_toroidalTangent, DiskJetData.partial, DiskJetData.map, pderiv_map]

theorem parameterAmplitude_polynomialJet_of_vanishing {δ : ℝ} {n : ℕ}
    (P : DiskPolynomial (parameterFunctions δ))
    (h : ∀ j, j.degree ≤ n → (P.coeff j).1 =ᶠ[𝓝 δ] 0) :
    JetEq n (MvPolynomial.map (parameterAmplitude δ) P) 0 := by
  intro j hj
  rw [coeff_map]
  simpa using parameterAmplitude_of_vanishing (h j hj)

/-- For the actual family, if the retained four geometric rows vanish
near the base parameter, their normalized first and second variations
satisfy the same polynomial rows in the truncated amplitude ring. -/
theorem parameterAmplitude_geometricRows {δ : ℝ} (q : DiskJetData (parameterFunctions δ))
    (L κ τ : parameterFunctions δ) (p rhsJ rhsS rhsA rhsC : DiskPolynomial (parameterFunctions δ))
    (hj : ∀ j, j.degree ≤ 2 → ((q.rawJacobian L κ τ rhsJ).coeff j).1 =ᶠ[𝓝 δ] 0)
    (hs : ∀ j, j.degree ≤ 3 → ((q.rawMetric L κ τ p rhsS).coeff j).1 =ᶠ[𝓝 δ] 0)
    (ha : ∀ j, j.degree ≤ 3 → ((q.rawCovariant L κ τ p rhsA 0).coeff j).1 =ᶠ[𝓝 δ] 0)
    (hc : ∀ j, j.degree ≤ 3 → ((q.rawCovariant L κ τ p rhsC 1).coeff j).1 =ᶠ[𝓝 δ] 0) :
    let f := parameterAmplitude δ
    let r := q.map f
    let L' := f L
    let κ' := f κ
    let τ' := f τ
    let p' := MvPolynomial.map f p
    JetEq 2 (r.rawJacobian L' κ' τ' (MvPolynomial.map f rhsJ)) 0 ∧
      JetEq 3 (r.rawMetric L' κ' τ' p' (MvPolynomial.map f rhsS)) 0 ∧
      JetEq 3 (r.rawCovariant L' κ' τ' p' (MvPolynomial.map f rhsA) 0) 0 ∧
      JetEq 3 (r.rawCovariant L' κ' τ' p' (MvPolynomial.map f rhsC) 1) 0 := by
  exact ⟨by simpa using parameterAmplitude_polynomialJet_of_vanishing _ hj,
    by simpa using parameterAmplitude_polynomialJet_of_vanishing _ hs,
    by simpa using parameterAmplitude_polynomialJet_of_vanishing _ ha,
    by simpa using parameterAmplitude_polynomialJet_of_vanishing _ hc⟩

end

end GarrenBoozer.NearAxis
