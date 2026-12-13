import GarrenBoozer.NearAxis.TriangularRecurrence

/-! Uniqueness of a homogeneous shape step up to its pure-u binormal
monomial. This comparison uses the same toroidal derivative on both
shapes and holds over the nilpotent amplitude rings. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Finsupp

noncomputable section

variable {K : Type*} [CommRing K]

structure HomogeneousShapeStep (K : Type*) [CommRing K] (n : ℕ) where
  tangent : DiskPolynomial K
  normal : DiskPolynomial K
  binormal : DiskPolynomial K
  tangent_homogeneous : tangent.IsHomogeneous n
  normal_homogeneous : normal.IsHomogeneous n
  binormal_homogeneous : binormal.IsHomogeneous n

def singleShapeTerm (D : DiskPolynomial K → DiskPolynomial K) (i : Fin 3)
    (p : DiskPolynomial K) : DiskJetData K := ⟨Pi.single i p, Pi.single i (D p)⟩

private theorem singleShapeTerm_order {n : ℕ} {D : DiskPolynomial K → DiskPolynomial K}
    (hD : ∀ p, p.IsHomogeneous n → (D p).IsHomogeneous n)
    (i : Fin 3) {p : DiskPolynomial K} (hp : p.IsHomogeneous n) :
    (singleShapeTerm D i p).VanishesBelow n := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa [singleShapeTerm] using ⟨vanishesBelow_of_homogeneous hp,
      vanishesBelow_of_homogeneous (hD p hp)⟩
  · simpa [singleShapeTerm, Pi.single_eq_of_ne hj] using
      And.intro (VanishesBelow.zero (K := K) n) (VanishesBelow.zero (K := K) n)

def HomogeneousShapeStep.apply (q : DiskJetData K) {n : ℕ} (s : HomogeneousShapeStep K n)
    (D : DiskPolynomial K → DiskPolynomial K) : DiskJetData K :=
  ((q + singleShapeTerm D 2 s.tangent) + singleShapeTerm D 0 s.normal) +
    singleShapeTerm D 1 s.binormal

theorem HomogeneousShapeStep.exists_higher {n : ℕ} (s : HomogeneousShapeStep K n)
    (q : DiskJetData K) (D : DiskPolynomial K → DiskPolynomial K)
    (hD : ∀ p, p.IsHomogeneous n → (D p).IsHomogeneous n) :
    ∃ r : DiskJetData K, r.VanishesBelow n ∧ s.apply q D = q+r := by
  refine ⟨singleShapeTerm D 2 s.tangent+
    (singleShapeTerm D 0 s.normal+singleShapeTerm D 1 s.binormal), ?_, ?_⟩
  · exact (singleShapeTerm_order hD 2 s.tangent_homogeneous).add
      ((singleShapeTerm_order hD 0 s.normal_homogeneous).add
        (singleShapeTerm_order hD 1 s.binormal_homogeneous))
  · simp only [HomogeneousShapeStep.apply,DiskJetData.add_assoc]

def HomogeneousShapeStep.Compatible (q : DiskJetData K) {n : ℕ} (s : HomogeneousShapeStep K (n+1))
    (D : DiskPolynomial K → DiskPolynomial K) (L κ τ : K)
    (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial K) : Prop :=
  let p := s.apply q D
  homogeneousComponent n (p.rawCovariant L κ τ pitch rhsA 0) = 0 ∧
    homogeneousComponent n (p.rawCovariant L κ τ pitch rhsC 1) = 0 ∧
    homogeneousComponent (n+1) (p.rawMetric L κ τ pitch rhsS) = 0 ∧
    homogeneousComponent n (p.rawJacobian L κ τ rhsJ) = 0

theorem HomogeneousShapeStep.solve_of_compatible {n : ℕ} (hn : 0 < n)
    (q : DiskJetData K) (s : HomogeneousShapeStep K (n+1))
    (D : DiskPolynomial K → DiskPolynomial K) (a L κ τ ΛZ ΛX ΛY : K)
    (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial K)
    (hD : ∀ p, p.IsHomogeneous (n+1) → (D p).IsHomogeneous (n+1))
    (hq : q.VanishesBelow 1) (hu : (q.partial 0 0).coeff 0 = a) (hv : (q.partial 1 0).coeff 0 = 0)
    (hdenZ : ((n+1 : ℕ) : K)*L*ΛZ = 1) (hdenX : 2*L^2*κ*ΛX = 1) (hdenY : L*a*ΛY = 1)
    (hs : s.Compatible q D L κ τ pitch rhsA rhsC rhsS rhsJ) :
    let qZ := q + singleShapeTerm D 2 s.tangent
    let qX := qZ + singleShapeTerm D 0 s.normal
    s.tangent = -(uPoly*homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0) +
      vPoly*homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1))*C ΛZ ∧
    s.normal = homogeneousComponent (n+1) (qZ.rawMetric L κ τ pitch rhsS)*C ΛX ∧
    pderiv 1 s.binormal = -homogeneousComponent n (qX.rawJacobian L κ τ rhsJ)*C ΛY := by
  have h := triangularRecurrence_of_rawRows_inverse hn q
    (singleShapeTerm D 2 s.tangent) (singleShapeTerm D 0 s.normal) (singleShapeTerm D 1 s.binormal)
    a L κ τ ΛZ ΛX ΛY pitch rhsA rhsC rhsS rhsJ hq
    (singleShapeTerm_order hD 2 s.tangent_homogeneous)
    (singleShapeTerm_order hD 0 s.normal_homogeneous)
    (singleShapeTerm_order hD 1 s.binormal_homogeneous)
    (by simp [singleShapeTerm]) (by simp [singleShapeTerm]) (by simp [singleShapeTerm])
    (by simp [singleShapeTerm]) (by simp [singleShapeTerm])
    hu hv hdenZ hdenX hdenY hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  simpa only [singleShapeTerm, Pi.single_eq_same, homogeneousComponent_eq_self s.tangent_homogeneous,
    homogeneousComponent_eq_self s.normal_homogeneous, homogeneousComponent_eq_self s.binormal_homogeneous] using h

theorem homogeneousShapeStep_unique_mod_binormal {n : ℕ} (hn : 0 < n)
    (q : DiskJetData K) (s₁ s₂ : HomogeneousShapeStep K (n+1))
    (D : DiskPolynomial K → DiskPolynomial K) (a L κ τ ΛZ ΛX ΛY : K)
    (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial K)
    (hD : ∀ p, p.IsHomogeneous (n+1) → (D p).IsHomogeneous (n+1))
    (hN : ∀ k : ℕ, IsUnit ((k : K)+1))
    (hq : q.VanishesBelow 1) (hu : (q.partial 0 0).coeff 0 = a) (hv : (q.partial 1 0).coeff 0 = 0)
    (hdenZ : ((n+1 : ℕ) : K)*L*ΛZ = 1) (hdenX : 2*L^2*κ*ΛX = 1) (hdenY : L*a*ΛY = 1)
    (h₁ : s₁.Compatible q D L κ τ pitch rhsA rhsC rhsS rhsJ)
    (h₂ : s₂.Compatible q D L κ τ pitch rhsA rhsC rhsS rhsJ) :
    s₁.tangent = s₂.tangent ∧ s₁.normal = s₂.normal ∧
      ∃ b : K, s₁.binormal-s₂.binormal = monomial (single 0 (n+1)) b := by
  obtain ⟨hZ₁, hX₁, hY₁⟩ := s₁.solve_of_compatible hn q D a L κ τ ΛZ ΛX ΛY
    pitch rhsA rhsC rhsS rhsJ hD hq hu hv hdenZ hdenX hdenY h₁
  obtain ⟨hZ₂, hX₂, hY₂⟩ := s₂.solve_of_compatible hn q D a L κ τ ΛZ ΛX ΛY
    pitch rhsA rhsC rhsS rhsJ hD hq hu hv hdenZ hdenX hdenY h₂
  have hZ := hZ₁.trans hZ₂.symm
  rw [hZ] at hX₁ hY₁
  have hX := hX₁.trans hX₂.symm
  rw [hX] at hY₁
  have hY : pderiv 1 (s₁.binormal-s₂.binormal) = 0 := by
    rw [map_sub, hY₁, hY₂, sub_self]
  exact ⟨hZ, hX, _, homogeneous_kernel_pderivV_of_units hN
    (s₁.binormal_homogeneous.sub s₂.binormal_homogeneous) hY⟩

end

end GarrenBoozer.NearAxis
