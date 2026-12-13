import GarrenBoozer.NearAxis.TriangularUniqueness

/-! An explicit evaluator for the successive shape coefficients. Its
scalar inverses are parameters, which permits using the same evaluator in
characteristic zero, good finite-field reductions, and amplitude rings. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Finsupp

noncomputable section

variable {K : Type*} [CommRing K]

def primitiveVWith (invSucc : ℕ → K) (p : DiskPolynomial K) : DiskPolynomial K :=
  ∑ d ∈ p.support, monomial (d + single 1 1) (p.coeff d * invSucc (d 1))

theorem pderiv_primitiveVWith (invSucc : ℕ → K) (p : DiskPolynomial K)
    (hInv : ∀ d ∈ p.support, ((d 1 : K)+1)*invSucc (d 1) = 1) :
    pderiv 1 (primitiveVWith invSucc p) = p := by
  have h d (hd : d ∈ p.support) :
      pderiv 1 (monomial (d + single 1 1) (p.coeff d*invSucc (d 1)) : DiskPolynomial K) =
        monomial d (p.coeff d) := by
    rw [pderiv_monomial, add_tsub_cancel_right]
    simp only [Finsupp.add_apply, single_eq_same, Nat.cast_add, Nat.cast_one]
    rw [mul_assoc, mul_comm (invSucc (d 1)), hInv d hd, mul_one]
  calc
    _ = ∑ d ∈ p.support, monomial d (p.coeff d) := by
      rw [primitiveVWith, map_sum]
      exact Finset.sum_congr rfl h
    _ = p := p.as_sum.symm

theorem primitiveVWith_homogeneous (invSucc : ℕ → K) {p : DiskPolynomial K} {n : ℕ}
    (hp : p.IsHomogeneous n) : (primitiveVWith invSucc p).IsHomogeneous (n+1) := by
  apply IsHomogeneous.sum
  intro d hd
  apply isHomogeneous_monomial
  have hdeg : d.degree = n := by
    rw [degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd)
  simp [map_add, hdeg]

theorem primitiveVWith_coeff_pure_u (invSucc : ℕ → K) (p : DiskPolynomial K) (n : ℕ) :
    (primitiveVWith invSucc p).coeff (single 0 n) = 0 := by
  simp only [primitiveVWith, coeff_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hd : (d + single 1 1 : Fin 2 →₀ ℕ) ≠ single 0 n := by
    intro he
    have h := congrArg (fun m : Fin 2 →₀ ℕ => m 1) he
    simp [Finsupp.add_apply] at h
  simp [coeff_monomial, hd]

theorem primitiveVWith_of_homogeneous {Y p : DiskPolynomial K} {n : ℕ} (invSucc : ℕ → K)
    (hN : ∀ k : ℕ, IsUnit ((k : K)+1))
    (hInv : ∀ d ∈ p.support, ((d 1 : K)+1)*invSucc (d 1) = 1)
    (hY : Y.IsHomogeneous (n+1)) (hp : p.IsHomogeneous n) (h : pderiv 1 Y = p) :
    Y = primitiveVWith invSucc p+monomial (single 0 (n+1)) (Y.coeff (single 0 (n+1))) := by
  have he := homogeneous_kernel_pderivV_of_units hN (hY.sub (primitiveVWith_homogeneous invSucc hp))
    (p := Y-primitiveVWith invSucc p) (by rw [map_sub, h, pderiv_primitiveVWith invSucc p hInv, sub_self])
  rw [coeff_sub, primitiveVWith_coeff_pure_u, sub_zero, sub_eq_iff_eq_add] at he
  simpa [add_comm] using he

/-- Compute the tangent term from the two old transverse covariant
rows, then the normal and binormal terms from the updated metric and
Jacobian. The free term is the coefficient of the pure-u monomial. -/
def triangularShapeCoefficients {n : ℕ} (q : DiskJetData K)
    (D : DiskPolynomial K → DiskPolynomial K) (L κ τ ΛZ ΛX ΛY h : K)
    (invSucc : ℕ → K) (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial K) :
    DiskPolynomial K × DiskPolynomial K × DiskPolynomial K :=
  let A := homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0)
  let B := homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1)
  let z := -(uPoly*A+vPoly*B)*C ΛZ
  let qZ := q+singleShapeTerm D 2 z
  let x := homogeneousComponent (n+1) (qZ.rawMetric L κ τ pitch rhsS)*C ΛX
  let qX := qZ+singleShapeTerm D 0 x
  let y := primitiveVWith invSucc (-homogeneousComponent n (qX.rawJacobian L κ τ rhsJ)*C ΛY) +
    monomial (single 0 (n+1)) h
  (z, x, y)

/-- The evaluator recovers the three homogeneous offsets of any
compatible shape with the specified free coefficient. -/
theorem triangularShapeCoefficients_of_compatible {n : ℕ} (hn : 0 < n)
    (q : DiskJetData K) (s : HomogeneousShapeStep K (n+1))
    (D : DiskPolynomial K → DiskPolynomial K) (a L κ τ ΛZ ΛX ΛY : K)
    (invSucc : ℕ → K) (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial K)
    (hD : ∀ p, p.IsHomogeneous (n+1) → (D p).IsHomogeneous (n+1))
    (hN : ∀ k : ℕ, IsUnit ((k : K)+1))
    (hInv : ∀ k ≤ n, ((k : K)+1)*invSucc k = 1)
    (hq : q.VanishesBelow 1) (hu : (q.partial 0 0).coeff 0 = a) (hv : (q.partial 1 0).coeff 0 = 0)
    (hdenZ : ((n+1 : ℕ) : K)*L*ΛZ = 1) (hdenX : 2*L^2*κ*ΛX = 1) (hdenY : L*a*ΛY = 1)
    (hs : s.Compatible q D L κ τ pitch rhsA rhsC rhsS rhsJ) :
    triangularShapeCoefficients (n := n) q D L κ τ ΛZ ΛX ΛY (s.binormal.coeff (single 0 (n+1)))
      invSucc pitch rhsA rhsC rhsS rhsJ = (s.tangent, s.normal, s.binormal) := by
  obtain ⟨hZ, hX, hY⟩ := s.solve_of_compatible hn q D a L κ τ ΛZ ΛX ΛY
    pitch rhsA rhsC rhsS rhsJ hD hq hu hv hdenZ hdenX hdenY hs
  let p := -homogeneousComponent n
    (((q+singleShapeTerm D 2 s.tangent)+singleShapeTerm D 0 s.normal).rawJacobian L κ τ rhsJ)*C ΛY
  have hp : p.IsHomogeneous n := by
    dsimp [p]
    rw [neg_mul, mul_comm, ← mul_neg]
    apply IsHomogeneous.C_mul
    exact (homogeneousComponent_isHomogeneous _ _).neg
  have hInvP (j : Fin 2 →₀ ℕ) (hj : j ∈ p.support) : ((j 1 : K)+1)*invSucc (j 1) = 1 := by
    apply hInv
    have he : j.degree = n := by
      rw [degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp hj)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at he
    omega
  have h := primitiveVWith_of_homogeneous invSucc hN hInvP s.binormal_homogeneous hp (show pderiv 1 s.binormal = p from hY)
  unfold triangularShapeCoefficients
  dsimp only []
  rw [← hZ, ← hX, ← h]

end

end GarrenBoozer.NearAxis
