import GarrenBoozer.NearAxis.TriangularRecurrence

/-! Derive the free binormal term in (12) from the raw covariant polynomials. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Matrix

noncomputable section

variable {K : Type*} [CommRing K]

def freeBinormalData (k : ℕ) (h h' : K) : DiskJetData K :=
  ⟨![0, C h * uPoly ^ (k + 2), 0], ![0, C h' * uPoly ^ (k + 2), 0]⟩

theorem freeBinormalData_order (k : ℕ) (h h' : K) : (freeBinormalData k h h').VanishesBelow (k + 2) := by
  intro i
  have hu : ((uPoly : DiskPolynomial K) ^ (k + 2)).IsHomogeneous (k + 2) := by
    simpa using (isHomogeneous_X (R := K) (0 : Fin 2)).pow (k + 2)
  fin_cases i
  · exact ⟨VanishesBelow.zero _, VanishesBelow.zero _⟩
  · exact ⟨vanishesBelow_of_homogeneous (hu.C_mul _), vanishesBelow_of_homogeneous (hu.C_mul _)⟩
  · exact ⟨VanishesBelow.zero _, VanishesBelow.zero _⟩

private theorem rawCovariant_difference (q r : DiskJetData K) (n : ℕ) (L κ τ : K)
    (pitch rhs : DiskPolynomial K) (j : Fin 2) :
    homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhs j) =
      homogeneousComponent n (q.rawCovariant L κ τ pitch rhs j) +
        homogeneousComponent n (q.partial j ⬝ᵥ r.fieldLineChange L κ τ pitch) +
        homogeneousComponent n (q.fieldLine L κ τ pitch ⬝ᵥ r.partial j) +
        homogeneousComponent n (r.partial j ⬝ᵥ r.fieldLineChange L κ τ pitch) := by
  have hEq : (q + r).rawCovariant L κ τ pitch rhs j =
      q.rawCovariant L κ τ pitch rhs j + (q.partial j ⬝ᵥ r.fieldLineChange L κ τ pitch) +
        (q.fieldLine L κ τ pitch ⬝ᵥ r.partial j) + (r.partial j ⬝ᵥ r.fieldLineChange L κ τ pitch) := by
    simp [DiskJetData.rawCovariant, DiskJetData.fieldLine_add, DiskJetData.partial_add,
      dotProduct, Fin.sum_univ_three]
    ring
  simp only [hEq, map_add]

/-- Restoring `h u^n` changes both covariants by the free-binormal shift.
The radial row also acquires the term `−Lτ a h u^n`. -/
theorem rawCovariants_freeBinormal (q : DiskJetData K) (k : ℕ) (a b c c' w h h' p L κ τ : K)
    (pitch rhsA rhsC : DiskPolynomial K)
    (hpitch : pitch.coeff 0 = w)
    (hU₀ : (q.partial 0 0).coeff 0 = a) (hU₁ : (q.partial 0 1).coeff 0 = b)
    (hV₀ : (q.partial 1 0).coeff 0 = 0) (hV₁ : (q.partial 1 1).coeff 0 = c)
    (hD₁ : homogeneousComponent 1 (q.fieldLine L κ τ pitch 1) =
      C p * uPoly + C (c' - w * b) * vPoly) :
    let r := freeBinormalData k h h'
    let n := k + 2
    (homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhsA 0) =
      homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0) +
        (freeBinormalShift k b c c' w h h' p).1 - C a * C (L * τ) * (C h * uPoly ^ (k + 2))) ∧
    (homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhsC 1) =
      homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1) +
        (freeBinormalShift k b c c' w h h' p).2) := by
  intro r n
  let H := C h * (uPoly : DiskPolynomial K) ^ (k + 2)
  let Hφ := C h' * (uPoly : DiskPolynomial K) ^ (k + 2)
  let Hu := C ((k + 2 : ℕ) * h) * (uPoly : DiskPolynomial K) ^ (k + 1)
  let d := Hφ - C w * Hu * vPoly
  let Δ := r.fieldLineChange L κ τ pitch
  have hUP (j : ℕ) : ((uPoly : DiskPolynomial K) ^ j).IsHomogeneous j := by
    simpa using (isHomogeneous_X (R := K) (0 : Fin 2)).pow j
  have hH : H.IsHomogeneous n := (hUP _).C_mul _
  have hHφ : Hφ.IsHomogeneous n := (hUP _).C_mul _
  have hHu : Hu.IsHomogeneous (k + 1) := (hUP _).C_mul _
  have hHuv : (Hu * vPoly).IsHomogeneous n := hHu.mul (isHomogeneous_X _ _)
  have hr : r.VanishesBelow n := freeBinormalData_order k h h'
  have hrU : r.partial 0 = ![0, Hu, 0] := by
    funext i
    fin_cases i <;> simp [r, freeBinormalData, Hu, DiskJetData.partial, pderiv_X, map_mul, map_natCast, map_ofNat]
    ring
  have hrV : r.partial 1 = 0 := by
    funext i
    fin_cases i <;> simp [r, freeBinormalData, DiskJetData.partial, pderiv_X]
  have hΔ : Δ = ![-(C (L * τ) * H), Hφ - pitch * (Hu * vPoly), 0] := by
    unfold Δ DiskJetData.fieldLineChange
    rw [hrU, hrV]
    funext i
    fin_cases i <;> simp [r, freeBinormalData, DiskJetData.toroidalChange, H, Hφ]
    ring
  have hΔ₀ : homogeneousComponent n (Δ 0) = -(C (L * τ) * H) := by
    rw [hΔ]
    change homogeneousComponent n (-(C (L * τ) * H)) = _
    rw [map_neg, homogeneousComponent_C_mul, homogeneousComponent_eq_self hH]
  have hΔ₁ : homogeneousComponent n (Δ 1) = d := by
    rw [hΔ]
    change homogeneousComponent n (Hφ - pitch * (Hu * vPoly)) = _
    rw [map_sub, homogeneousComponent_eq_self hHφ,
      homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hHuv), hpitch,
      homogeneousComponent_eq_self hHuv]
    unfold d
    ring
  have hΔ₂ : homogeneousComponent n (Δ 2) = 0 := by rw [hΔ]; simp
  have hDotU : homogeneousComponent n (q.partial 0 ⬝ᵥ Δ) =
      -(C a * C (L * τ) * H) + C b * d := by
    rw [dot_homogeneousComponent (hr.fieldLineChange L κ τ pitch)]
    change (∑ i : Fin 3, C ((q.partial 0 i).coeff 0) * homogeneousComponent n (Δ i)) = _
    simp [Fin.sum_univ_three, hU₀, hU₁, hΔ₀, hΔ₁, hΔ₂, mul_assoc]
  have hDotV : homogeneousComponent n (q.partial 1 ⬝ᵥ Δ) = C c * d := by
    rw [dot_homogeneousComponent (hr.fieldLineChange L κ τ pitch)]
    change (∑ i : Fin 3, C ((q.partial 1 i).coeff 0) * homogeneousComponent n (Δ i)) = _
    simp [Fin.sum_univ_three, hV₀, hV₁, hΔ₀, hΔ₁, hΔ₂]
  have hDotY : homogeneousComponent n (q.fieldLine L κ τ pitch ⬝ᵥ r.partial 0) =
      (C p * uPoly + C (c' - w * b) * vPoly) * Hu := by
    have hMul : q.fieldLine L κ τ pitch ⬝ᵥ r.partial 0 = q.fieldLine L κ τ pitch 1 * Hu := by
      rw [hrU]
      simp [dotProduct, Fin.sum_univ_three]
    have hn : n = 1 + (k + 1) := by dsimp [n]; omega
    rw [hMul, hn, homogeneousComponent_mul_of_homogeneous hHu, hD₁]
  have hSquare : homogeneousComponent n (r.partial 0 ⬝ᵥ Δ) = 0 := by
    have h := dot_vanishesBelow (A := r.partial 0) (B := Δ)
      (fun i ↦ (hr i).1.pderiv 0) (hr.fieldLineChange L κ τ pitch)
    exact h.homogeneousComponent_eq_zero (by dsimp [n]; omega)
  have hAtom : d = C h' * uPoly ^ (k + 2) - C ((k + 2 : ℕ) * w * h) * uPoly ^ (k + 1) * vPoly := by
    simp only [d, Hφ, Hu, map_mul]
    ring
  have hA : homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhsA 0) =
      homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0) +
        (freeBinormalShift k b c c' w h h' p).1 - C a * C (L * τ) * H := by
    rw [rawCovariant_difference, hDotU, hDotY, hSquare, hAtom]
    simp only [freeBinormalShift, Hu]
    ring
  have hC : homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhsC 1) =
      homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1) +
        (freeBinormalShift k b c c' w h h' p).2 := by
    rw [rawCovariant_difference, hDotV, hrV, hAtom]
    simp [freeBinormalShift, dotProduct]
  exact ⟨hA,hC⟩

/-- Restoring `h u^n` changes the curl by the free-binormal shift in Eq. (12).
The term `−Lτ a h u^n` in the radial row is annihilated by `∂v`. -/
theorem rawCurl_freeBinormal (q : DiskJetData K) (k : ℕ) (a b c c' w h h' p L κ τ : K)
    (pitch rhsA rhsC : DiskPolynomial K)
    (hpitch : pitch.coeff 0 = w)
    (hU₀ : (q.partial 0 0).coeff 0 = a) (hU₁ : (q.partial 0 1).coeff 0 = b)
    (hV₀ : (q.partial 1 0).coeff 0 = 0) (hV₁ : (q.partial 1 1).coeff 0 = c)
    (hD₁ : homogeneousComponent 1 (q.fieldLine L κ τ pitch 1) =
      C p * uPoly + C (c' - w * b) * vPoly) :
    let r := freeBinormalData k h h'
    let n := k + 2
    transverseCurl (homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhsA 0))
      (homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhsC 1)) =
    transverseCurl (homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0))
      (homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1)) +
      transverseCurl (freeBinormalShift k b c c' w h h' p).1 (freeBinormalShift k b c c' w h h' p).2 := by
  intro r n
  obtain ⟨hA,hC⟩ := rawCovariants_freeBinormal q k a b c c' w h h' p L κ τ
    pitch rhsA rhsC hpitch hU₀ hU₁ hV₀ hV₁ hD₁
  rw [hA,hC]
  simp [transverseCurl,pderiv_X]
  ring

def DiskJetData.curlRow (q : DiskJetData K) (n : ℕ) (L κ τ : K) (pitch rhsA rhsC : DiskPolynomial K) :
    DiskPolynomial K :=
  transverseCurl (homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0))
    (homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1))

/-- The exact residuals, with all higher-order shape allowed, force the curl
of the particular n-th shape plus the two corrections of Eq. (12) to vanish. -/
theorem curlRow_freeBinormal_of_rawRows (q rHigh : DiskJetData K) (k : ℕ)
    (a b c c' w h h' p L κ τ : K) (pitch rhsA rhsC : DiskPolynomial K)
    (hq : q.VanishesBelow 1) (hHigh : rHigh.VanishesBelow (k + 3))
    (hpitch : pitch.coeff 0 = w)
    (hU₀ : (q.partial 0 0).coeff 0 = a) (hU₁ : (q.partial 0 1).coeff 0 = b)
    (hV₀ : (q.partial 1 0).coeff 0 = 0) (hV₁ : (q.partial 1 1).coeff 0 = c)
    (hD₁ : homogeneousComponent 1 (q.fieldLine L κ τ pitch 1) =
      C p * uPoly + C (c' - w * b) * vPoly)
    (hA : homogeneousComponent (k + 2) (((q + freeBinormalData k h h') + rHigh).rawCovariant L κ τ pitch rhsA 0) = 0)
    (hC : homogeneousComponent (k + 2) (((q + freeBinormalData k h h') + rHigh).rawCovariant L κ τ pitch rhsC 1) = 0) :
    q.curlRow (k + 2) L κ τ pitch rhsA rhsC +
      (C ((k + 2 : ℕ) * (c * h' + (2 * b * w - c') * h)) * uPoly ^ (k + 1) -
      C ((k + 2 : ℕ) * (k + 1 : ℕ) * c * w * h) * uPoly ^ k * vPoly) = 0 := by
  have hq' := hq.add ((freeBinormalData_order k h h').mono (by omega : 1 ≤ k + 2))
  have hHigh' : rHigh.VanishesBelow (k + 2 + 1) := by simpa only [Nat.add_assoc] using hHigh
  have hz : (q + freeBinormalData k h h').curlRow (k + 2) L κ τ pitch rhsA rhsC = 0 := by
    unfold DiskJetData.curlRow
    have h := DiskJetData.rawCurl_ignoreHigher (q := q + freeBinormalData k h h') (r := rHigh) (n := k + 2)
      hq' hHigh' L κ τ pitch rhsA rhsC
    rw [hA, hC] at h
    simpa [transverseCurl] using h.symm
  have hUpdate : (q + freeBinormalData k h h').curlRow (k + 2) L κ τ pitch rhsA rhsC =
      q.curlRow (k + 2) L κ τ pitch rhsA rhsC +
        transverseCurl (freeBinormalShift k b c c' w h h' p).1 (freeBinormalShift k b c c' w h h' p).2 :=
    rawCurl_freeBinormal q k a b c c' w h h' p L κ τ pitch rhsA rhsC hpitch hU₀ hU₁ hV₀ hV₁ hD₁
  have hShift := transverseCurl_freeBinormalShift k b c c' w h h' p
  exact ((congrArg (q.curlRow (k + 2) L κ τ pitch rhsA rhsC + ·) hShift.symm).trans hUpdate.symm).trans hz

end

end GarrenBoozer.NearAxis
