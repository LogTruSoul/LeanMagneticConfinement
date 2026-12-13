import GarrenBoozer.NearAxis.ResidualVariation

/-! A polynomial whose coefficients satisfy a subring predicate can be
viewed over that subring. The underlying polynomial is preserved. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

theorem JetEq.map {n : ℕ} {p q : DiskPolynomial R} (h : JetEq n p q) (f : R →+* S) :
    JetEq n (MvPolynomial.map f p) (MvPolynomial.map f q) := by
  intro d hd
  simp only [coeff_map, h d hd]

theorem jetEq_of_injectiveMap {n : ℕ} {p q : DiskPolynomial R} (f : R →+* S)
    (hf : Function.Injective f) (h : JetEq n (MvPolynomial.map f p) (MvPolynomial.map f q)) :
    JetEq n p q := by
  intro d hd
  exact hf (by simpa only [coeff_map] using h d hd)

def restrictPolynomialScalars (A : Subring R) (p : DiskPolynomial R)
    (hp : ∀ n, p.coeff n ∈ A) : DiskPolynomial A :=
  ∑ a ∈ p.support, monomial a ⟨p.coeff a, hp a⟩

@[simp] theorem map_restrictPolynomialScalars (A : Subring R) (p : DiskPolynomial R)
    (hp : ∀ n, p.coeff n ∈ A) :
    MvPolynomial.map A.subtype (restrictPolynomialScalars A p hp) = p := by
  simp only [restrictPolynomialScalars, map_sum, map_monomial]
  exact p.as_sum.symm

@[simp] theorem coeff_restrictPolynomialScalars (A : Subring R) (p : DiskPolynomial R)
    (hp : ∀ n, p.coeff n ∈ A) (a : Fin 2 →₀ ℕ) :
    (restrictPolynomialScalars A p hp).coeff a = ⟨p.coeff a, hp a⟩ := by
  apply Subtype.ext
  exact (coeff_map A.subtype _ _).symm.trans
    (congrArg (fun r : DiskPolynomial R => r.coeff a) (map_restrictPolynomialScalars A p hp))

def DiskJetData.restrictScalars (A : Subring R) (q : DiskJetData R)
    (hs : ∀ i a, (q.shape i).coeff a ∈ A) (ht : ∀ i a, (q.toroidal i).coeff a ∈ A) :
    DiskJetData A :=
  ⟨fun i => restrictPolynomialScalars A (q.shape i) (hs i),
    fun i => restrictPolynomialScalars A (q.toroidal i) (ht i)⟩

@[simp] theorem DiskJetData.map_restrictScalars (A : Subring R) (q : DiskJetData R)
    (hs : ∀ i a, (q.shape i).coeff a ∈ A) (ht : ∀ i a, (q.toroidal i).coeff a ∈ A) :
    (q.restrictScalars A hs ht).map A.subtype = q := by
  apply congrArg₂ DiskJetData.mk <;> funext i <;> simp [DiskJetData.map, DiskJetData.restrictScalars]

end

end GarrenBoozer.NearAxis
