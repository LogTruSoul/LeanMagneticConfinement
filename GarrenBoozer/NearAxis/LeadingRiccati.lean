import GarrenBoozer.NearAxis.TriangularRecurrence

/-! The degree-one covariant equation of the actual planar ellipse
forces the Riccati relation after the next longitudinal gradient drops
out. All formulas are valid in the parameter-variation ring. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Matrix

noncomputable section

variable {K : Type*} [CommRing K]

def leadingPlanarEllipse (a b c a' b' c' : K) : DiskJetData K :=
  ⟨![C a*uPoly, C b*uPoly+C c*vPoly, 0], ![C a'*uPoly, C b'*uPoly+C c'*vPoly, 0]⟩

theorem leadingPlanarEllipse_order (a b c a' b' c' : K) :
    (leadingPlanarEllipse a b c a' b' c').VanishesBelow 1 := by
  have hU (x : K) : VanishesBelow 1 (C x*uPoly) :=
    vanishesBelow_of_homogeneous ((isHomogeneous_X (R := K) (0 : Fin 2)).C_mul x)
  have hV (x : K) : VanishesBelow 1 (C x*vPoly) :=
    vanishesBelow_of_homogeneous ((isHomogeneous_X (R := K) (1 : Fin 2)).C_mul x)
  intro i
  fin_cases i
  · exact ⟨hU a, hU a'⟩
  · exact ⟨(hU b).add (hV c), (hU b').add (hV c')⟩
  · exact ⟨VanishesBelow.zero _, VanishesBelow.zero _⟩

theorem leadingPlanarEllipse_fieldLine (a b c a' b' c' w L κ τ : K)
    (p : DiskPolynomial K) (hP : p.coeff 0 = w) :
    let q := leadingPlanarEllipse a b c a' b' c'
    homogeneousComponent 1 (q.fieldLine L κ τ p 0) = leadingNormal a b c a' w L τ ∧
      homogeneousComponent 1 (q.fieldLine L κ τ p 1) = leadingBinormal a b c b' c' w L τ := by
  intro q
  have hf₀ : q.fieldLine L κ τ p 0 = C (a'-L*τ*b)*uPoly+C (-(L*τ*c))*vPoly-p*(C a*vPoly) := by
    simp [q, leadingPlanarEllipse, DiskJetData.fieldLine, DiskJetData.fieldLineChange,
      DiskJetData.toroidalChange, DiskJetData.partial, pderiv_X, uPoly, vPoly, map_mul, map_sub]
    ring
  have hf₁ : q.fieldLine L κ τ p 1 = C (b'+L*τ*a)*uPoly+C c'*vPoly+p*(C c*uPoly)-p*(C b*vPoly) := by
    simp [q, leadingPlanarEllipse, DiskJetData.fieldLine, DiskJetData.fieldLineChange,
      DiskJetData.toroidalChange, DiskJetData.partial, pderiv_X, uPoly, vPoly, map_mul, map_add]
    ring
  have hU (x : K) : (C x*uPoly).IsHomogeneous 1 := ((isHomogeneous_X (R := K) (0 : Fin 2)).C_mul x)
  have hV (x : K) : (C x*vPoly).IsHomogeneous 1 := ((isHomogeneous_X (R := K) (1 : Fin 2)).C_mul x)
  have hp (z : DiskPolynomial K) (hz : z.IsHomogeneous 1) :
      homogeneousComponent 1 (p*z) = C w*z := by
    rw [homogeneousComponent_mul_of_homogeneous (n := 0) hz, homogeneousComponent_zero, hP]
  constructor
  · rw [hf₀, map_sub, map_add, homogeneousComponent_eq_self (hU _),
      homogeneousComponent_eq_self (hV _), hp _ (hV a)]
    simp only [leadingNormal, map_sub, map_mul, map_neg]
    ring
  · rw [hf₁, map_sub, map_add, map_add, homogeneousComponent_eq_self (hU _),
      homogeneousComponent_eq_self (hV _), hp _ (hU c), hp _ (hV b)]
    simp only [leadingBinormal, map_sub, map_mul, map_add]
    ring

theorem leadingPlanarEllipse_covariantU (a b c a' b' c' w L κ τ β I₂ T₀ : K)
    (p rhs : DiskPolynomial K) (hP : p.coeff 0 = w)
    (hR : homogeneousComponent 1 rhs = C T₀ * (C β*uPoly-C I₂*vPoly)) :
    homogeneousComponent 1 ((leadingPlanarEllipse a b c a' b' c').rawCovariant L κ τ p rhs 0) =
      linearCovariantU a b c a' b' c' w L τ β I₂ T₀ := by
  let q := leadingPlanarEllipse a b c a' b' c'
  have hLine := leadingPlanarEllipse_fieldLine a b c a' b' c' w L κ τ p hP
  have hp : q.partial 0 = ![C a, C b, 0] := by
    funext i
    fin_cases i <;> simp [q, leadingPlanarEllipse, DiskJetData.partial, pderiv_X, uPoly, vPoly]
  have hdot : (q.fieldLine L κ τ p ⬝ᵥ q.partial 0) =
      C a*(q.fieldLine L κ τ p 0)+C b*(q.fieldLine L κ τ p 1) := by
    simp [hp, dotProduct, Fin.sum_univ_three, mul_comm]
  change homogeneousComponent 1 (q.rawCovariant L κ τ p rhs 0) = _
  rw [DiskJetData.rawCovariant, hdot, map_sub, map_add, homogeneousComponent_C_mul,
    homogeneousComponent_C_mul, hLine.1, hLine.2, hR]
  rfl

theorem leadingPlanarEllipse_covariantV (a b c a' b' c' w L κ τ β I₂ T₀ : K)
    (p rhs : DiskPolynomial K) (hP : p.coeff 0 = w)
    (hR : homogeneousComponent 1 rhs = C T₀ * (C β*vPoly+C I₂*uPoly)) :
    homogeneousComponent 1 ((leadingPlanarEllipse a b c a' b' c').rawCovariant L κ τ p rhs 1) =
      linearCovariantV a b c b' c' w L τ β I₂ T₀ := by
  let q := leadingPlanarEllipse a b c a' b' c'
  have hLine := leadingPlanarEllipse_fieldLine a b c a' b' c' w L κ τ p hP
  have hp : q.partial 1 = ![0, C c, 0] := by
    funext i
    fin_cases i <;> simp [q, leadingPlanarEllipse, DiskJetData.partial, pderiv_X, uPoly, vPoly]
  have hdot : (q.fieldLine L κ τ p ⬝ᵥ q.partial 1) = C c*(q.fieldLine L κ τ p 1) := by
    simp [hp, dotProduct, Fin.sum_univ_three, mul_comm]
  change homogeneousComponent 1 (q.rawCovariant L κ τ p rhs 1) = _
  rw [DiskJetData.rawCovariant, hdot, map_sub, homogeneousComponent_C_mul, hLine.2, hR]
  rfl

theorem leadingRiccati_of_rawCovariants (a c a' c' σ σ' w L κ τ β I₂ T₀ : K)
    (r : DiskJetData K) (hr : r.VanishesBelow 2) (hInv : a*c = 1)
    (p rhsA rhsC : DiskPolynomial K) (hP : p.coeff 0 = w)
    (hRhsA : homogeneousComponent 1 rhsA = C T₀*(C β*uPoly-C I₂*vPoly))
    (hRhsC : homogeneousComponent 1 rhsC = C T₀*(C β*vPoly+C I₂*uPoly))
    (hRows : let q := leadingPlanarEllipse a (σ*c) c a' (σ'*c+σ*c') c'+r
      homogeneousComponent 1 (q.rawCovariant L κ τ p rhsA 0) = 0 ∧
      homogeneousComponent 1 (q.rawCovariant L κ τ p rhsC 1) = 0) :
    σ'+w*(1+σ^2+a^4)-2*a^2*(T₀*I₂-L*τ) = 0 := by
  have h := retainedCurl_of_rawRows (leadingPlanarEllipse_order a (σ*c) c a' (σ'*c+σ*c') c')
    hr L κ τ p rhsA rhsC hRows.1 hRows.2
  rw [leadingPlanarEllipse_covariantU a (σ*c) c a' (σ'*c+σ*c') c' w L κ τ β I₂ T₀ p rhsA hP hRhsA,
    leadingPlanarEllipse_covariantV a (σ*c) c a' (σ'*c+σ*c') c' w L κ τ β I₂ T₀ p rhsC hP hRhsC] at h
  exact riccati_of_linearCovariant_of_inverse a c a' c' σ σ' w L τ β I₂ T₀ hInv h

end

end GarrenBoozer.NearAxis
