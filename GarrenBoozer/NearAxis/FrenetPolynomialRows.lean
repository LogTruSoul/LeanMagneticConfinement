import GarrenBoozer.NearAxis.TriangularShape

/-! The raw transverse residuals evaluated on polynomial Frenet shape data.
All field-strength and flux-profile terms stay fixed during a shape update. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Matrix

noncomputable section

variable {K : Type*} [CommRing K]

structure DiskJetData (K : Type*) [CommRing K] where
  /-- Coordinate offsets in normal, binormal, tangent order. -/
  shape : ShapeVector K
  /-- Pointwise toroidal derivative of those three offsets. -/
  toroidal : ShapeVector K

instance : Add (DiskJetData K) := ⟨fun a b ↦ ⟨a.shape + b.shape, a.toroidal + b.toroidal⟩⟩

@[simp] theorem DiskJetData.shape_add (q r : DiskJetData K) : (q + r).shape = q.shape + r.shape := rfl
@[simp] theorem DiskJetData.toroidal_add (q r : DiskJetData K) :
    (q + r).toroidal = q.toroidal + r.toroidal := rfl

theorem DiskJetData.add_assoc (q r s : DiskJetData K) : (q + r) + s = q + (r + s) := by
  exact congrArg₂ DiskJetData.mk (_root_.add_assoc q.shape r.shape s.shape)
    (_root_.add_assoc q.toroidal r.toroidal s.toroidal)

def DiskJetData.VanishesBelow (q : DiskJetData K) (n : ℕ) : Prop :=
  ∀ i : Fin 3, NearAxis.VanishesBelow n (q.shape i) ∧ NearAxis.VanishesBelow n (q.toroidal i)

theorem DiskJetData.VanishesBelow.add {q r : DiskJetData K} {n : ℕ}
    (hq : q.VanishesBelow n) (hr : r.VanishesBelow n) : (q + r).VanishesBelow n :=
  fun i ↦ ⟨(hq i).1.add (hr i).1, (hq i).2.add (hr i).2⟩

theorem DiskJetData.VanishesBelow.mono {q : DiskJetData K} {n m : ℕ}
    (hq : q.VanishesBelow n) (h : m ≤ n) : q.VanishesBelow m :=
  fun i ↦ ⟨(hq i).1.mono h, (hq i).2.mono h⟩

def DiskJetData.partial (q : DiskJetData K) (j : Fin 2) : ShapeVector K :=
  fun i ↦ pderiv j (q.shape i)

def DiskJetData.toroidalChange (q : DiskJetData K) (L κ τ : K) : ShapeVector K :=
  ![q.toroidal 0 - C (L * τ) * q.shape 1 + C (L * κ) * q.shape 2,
    q.toroidal 1 + C (L * τ) * q.shape 0,
    q.toroidal 2 - C (L * κ) * q.shape 0]

def DiskJetData.toroidalTangent (q : DiskJetData K) (L κ τ : K) : ShapeVector K :=
  ![0, 0, C L] + q.toroidalChange L κ τ

def DiskJetData.fieldLineChange (q : DiskJetData K) (L κ τ : K) (pitch : DiskPolynomial K) : ShapeVector K :=
  fun i ↦ q.toroidalChange L κ τ i + pitch * (uPoly * q.partial 1 i - vPoly * q.partial 0 i)

def DiskJetData.fieldLine (q : DiskJetData K) (L κ τ : K) (pitch : DiskPolynomial K) : ShapeVector K :=
  ![0, 0, C L] + q.fieldLineChange L κ τ pitch

theorem DiskJetData.partial_add (q r : DiskJetData K) (j : Fin 2) :
    (q + r).partial j = q.partial j + r.partial j := by
  funext i
  exact map_add (pderiv j) (q.shape i) (r.shape i)

theorem DiskJetData.partial_axis_add {q r : DiskJetData K} (hr : r.VanishesBelow 2)
    (j : Fin 2) (i : Fin 3) : ((q + r).partial j i).coeff 0 = (q.partial j i).coeff 0 := by
  have hzero := (hr i).1.pderiv (n := 1) j 0 (by simp)
  rw [partial_add]
  simp [DiskJetData.partial, hzero]

theorem DiskJetData.toroidalChange_add (q r : DiskJetData K) (L κ τ : K) :
    (q + r).toroidalChange L κ τ = q.toroidalChange L κ τ + r.toroidalChange L κ τ := by
  funext i
  fin_cases i <;> simp [toroidalChange] <;> ring

theorem DiskJetData.toroidalTangent_add (q r : DiskJetData K) (L κ τ : K) :
    (q + r).toroidalTangent L κ τ = q.toroidalTangent L κ τ + r.toroidalChange L κ τ := by
  rw [toroidalTangent, toroidalChange_add, ← _root_.add_assoc, toroidalTangent]

theorem DiskJetData.fieldLineChange_add (q r : DiskJetData K) (L κ τ : K) (pitch : DiskPolynomial K) :
    (q + r).fieldLineChange L κ τ pitch = q.fieldLineChange L κ τ pitch + r.fieldLineChange L κ τ pitch := by
  funext i
  simp [fieldLineChange, toroidalChange_add, partial_add]
  ring

theorem DiskJetData.fieldLine_add (q r : DiskJetData K) (L κ τ : K) (pitch : DiskPolynomial K) :
    (q + r).fieldLine L κ τ pitch = q.fieldLine L κ τ pitch + r.fieldLineChange L κ τ pitch := by
  rw [fieldLine, fieldLineChange_add, ← _root_.add_assoc, fieldLine]

theorem DiskJetData.VanishesBelow.toroidalChange {q : DiskJetData K} {n : ℕ}
    (h : q.VanishesBelow n) (L κ τ : K) (i : Fin 3) :
    NearAxis.VanishesBelow n (q.toroidalChange L κ τ i) := by
  fin_cases i
  · exact (((h 0).2.sub ((h 1).1.mul_left _)).add ((h 2).1.mul_left _))
  · exact (h 1).2.add ((h 0).1.mul_left _)
  · exact (h 2).2.sub ((h 0).1.mul_left _)

theorem DiskJetData.VanishesBelow.fieldLineChange {q : DiskJetData K} {n : ℕ}
    (h : q.VanishesBelow n) (L κ τ : K) (pitch : DiskPolynomial K) (i : Fin 3) :
    NearAxis.VanishesBelow n (q.fieldLineChange L κ τ pitch i) := by
  cases n with
  | zero => exact vanishesBelow_zero _
  | succ n =>
    have hu : NearAxis.VanishesBelow 1 (uPoly : DiskPolynomial K) :=
      vanishesBelow_of_homogeneous (isHomogeneous_X _ _)
    have hv : NearAxis.VanishesBelow 1 (vPoly : DiskPolynomial K) :=
      vanishesBelow_of_homogeneous (isHomogeneous_X _ _)
    have han := (hu.mul ((h i).1.pderiv 1)).sub (hv.mul ((h i).1.pderiv 0))
    exact (h.toroidalChange L κ τ i).add ((han.mono (by omega)).mul_left pitch)

theorem DiskJetData.fieldLine_coeff_axis (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (L κ τ : K) (pitch : DiskPolynomial K) (i : Fin 3) :
    (q.fieldLine L κ τ pitch i).coeff 0 = ((![0, 0, C L] : ShapeVector K) i).coeff 0 := by
  have hz := hq.fieldLineChange L κ τ pitch i 0 (by simp)
  simp [fieldLine, hz]

def DiskJetData.rawJacobian (q : DiskJetData K) (L κ τ : K) (rhs : DiskPolynomial K) : DiskPolynomial K :=
  ((q.partial 0 ⨯₃ q.partial 1) ⬝ᵥ q.toroidalTangent L κ τ) - rhs

def DiskJetData.rawMetric (q : DiskJetData K) (L κ τ : K) (pitch rhs : DiskPolynomial K) : DiskPolynomial K :=
  (q.fieldLine L κ τ pitch ⬝ᵥ q.fieldLine L κ τ pitch) - rhs

def DiskJetData.rawCovariant (q : DiskJetData K) (L κ τ : K) (pitch rhs : DiskPolynomial K) (j : Fin 2) :
    DiskPolynomial K := (q.fieldLine L κ τ pitch ⬝ᵥ q.partial j) - rhs

/-- The first step of (11), also valid for the gradient of the discarded
quartic longitudinal term. -/
theorem DiskJetData.rawCovariant_update {q r : DiskJetData K} {n : ℕ}
    (hq : q.VanishesBelow 1) (hr : r.VanishesBelow (n + 1))
    (L κ τ : K) (pitch rhs : DiskPolynomial K) (j : Fin 2) :
    homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhs j) =
      homogeneousComponent n (q.rawCovariant L κ τ pitch rhs j) +
        C L * pderiv j (homogeneousComponent (n + 1) (r.shape 2)) := by
  let D := q.fieldLine L κ τ pitch
  have h₀ : (D 0).coeff 0 = 0 := by simpa [D] using q.fieldLine_coeff_axis hq L κ τ pitch 0
  have h₁ : (D 1).coeff 0 = 0 := by simpa [D] using q.fieldLine_coeff_axis hq L κ τ pitch 1
  have h₂ : (D 2).coeff 0 = L := by simpa [D] using q.fieldLine_coeff_axis hq L κ τ pitch 2
  have hUpdate := transverseCovariant_shapeUpdate D (q.partial j) (r.fieldLineChange L κ τ pitch) (r.partial j) L
    h₀ h₁ h₂ (hr.fieldLineChange L κ τ pitch) (fun i ↦ (hr i).1.pderiv j)
  simp only [rawCovariant, fieldLine_add, partial_add, map_sub]
  rw [map_sub] at hUpdate
  simp only [DiskJetData.partial, homogeneousComponent_pderiv] at hUpdate
  dsimp only [D] at hUpdate
  linear_combination (norm := ring_nf) hUpdate

theorem DiskJetData.rawMetric_update {q r : DiskJetData K} {n : ℕ} (hn : 0 < n)
    (hq : q.VanishesBelow 1) (hr : r.VanishesBelow n)
    (hrZ : r.shape 2 = 0) (hrZφ : r.toroidal 2 = 0)
    (L κ τ : K) (pitch rhs : DiskPolynomial K) :
    homogeneousComponent n ((q + r).rawMetric L κ τ pitch rhs) =
      homogeneousComponent n (q.rawMetric L κ τ pitch rhs) -
        C (2 * L ^ 2 * κ) * homogeneousComponent n (r.shape 0) := by
  let D := q.fieldLine L κ τ pitch
  have h₀ : (D 0).coeff 0 = 0 := by simpa [D] using q.fieldLine_coeff_axis hq L κ τ pitch 0
  have h₁ : (D 1).coeff 0 = 0 := by simpa [D] using q.fieldLine_coeff_axis hq L κ τ pitch 1
  have h₂ : (D 2).coeff 0 = L := by simpa [D] using q.fieldLine_coeff_axis hq L κ τ pitch 2
  have hr₂ : r.fieldLineChange L κ τ pitch 2 = -(C (L * κ) * r.shape 0) := by
    simp [fieldLineChange, toroidalChange, DiskJetData.partial, hrZ, hrZφ]
  have hUpdate := metric_shapeUpdate hn D (r.fieldLineChange L κ τ pitch) L h₀ h₁ h₂
    (hr.fieldLineChange L κ τ pitch)
  simp only [rawMetric, fieldLine_add, map_sub]
  rw [map_sub, hr₂, map_neg, homogeneousComponent_C_mul] at hUpdate
  simp only [map_mul, map_pow, map_ofNat] at hUpdate ⊢
  dsimp only [D] at hUpdate
  linear_combination (norm := ring_nf) hUpdate

theorem DiskJetData.rawJacobian_update {q r : DiskJetData K} {n : ℕ}
    (hq : q.VanishesBelow 1) (hr : r.VanishesBelow (n + 1))
    (hrX : r.shape 0 = 0) (hrZ : r.shape 2 = 0)
    (a L κ τ : K) (rhs : DiskPolynomial K)
    (hU : (q.partial 0 0).coeff 0 = a) (hV : (q.partial 1 0).coeff 0 = 0) :
    homogeneousComponent n ((q + r).rawJacobian L κ τ rhs) =
      homogeneousComponent n (q.rawJacobian L κ τ rhs) +
        C (L * a) * pderiv 1 (homogeneousComponent (n + 1) (r.shape 1)) := by
  let Φ := q.toroidalTangent L κ τ
  have hΦ₀ : (Φ 0).coeff 0 = 0 := by
    have hq₀ := hq.toroidalChange L κ τ 0 0 (by simp)
    change (((![0, 0, C L] : ShapeVector K) 0) + q.toroidalChange L κ τ 0).coeff 0 = 0
    rw [show ((![0, 0, C L] : ShapeVector K) 0) = 0 from rfl, zero_add, hq₀]
  have hΦ₂ : (Φ 2).coeff 0 = L := by
    have hq₂ := hq.toroidalChange L κ τ 2 0 (by simp)
    change (((![0, 0, C L] : ShapeVector K) 2) + q.toroidalChange L κ τ 2).coeff 0 = L
    rw [show ((![0, 0, C L] : ShapeVector K) 2) = C L from rfl]
    simp [hq₂]
  have hPart (j : Fin 2) : r.partial j = ![0, pderiv j (r.shape 1), 0] := by
    funext i
    fin_cases i <;> simp [DiskJetData.partial, hrX, hrZ]
  have hUpdate := jacobian_shapeUpdate (q.partial 0) (q.partial 1) Φ (r.toroidalChange L κ τ)
    (pderiv 0 (r.shape 1)) (pderiv 1 (r.shape 1)) a L hU hV hΦ₀ hΦ₂
    ((hr 1).1.pderiv 0) ((hr 1).1.pderiv 1) (hr.toroidalChange L κ τ)
  simp only [rawJacobian, partial_add, toroidalTangent_add, hPart, map_sub]
  rw [map_sub, homogeneousComponent_pderiv] at hUpdate
  dsimp only [Φ] at hUpdate
  linear_combination (norm := ring_nf) hUpdate

/-- Higher shape affects the covariant rows only by the longitudinal
gradient at the last retained degree, which drops out of the transverse curl. -/
theorem DiskJetData.rawCurl_ignoreHigher {q r : DiskJetData K} {n : ℕ}
    (hq : q.VanishesBelow 1) (hr : r.VanishesBelow (n + 1))
    (L κ τ : K) (pitch rhsU rhsV : DiskPolynomial K) :
    transverseCurl (homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhsU 0))
      (homogeneousComponent n ((q + r).rawCovariant L κ τ pitch rhsV 1)) =
    transverseCurl (homogeneousComponent n (q.rawCovariant L κ τ pitch rhsU 0))
      (homogeneousComponent n (q.rawCovariant L κ τ pitch rhsV 1)) := by
  rw [rawCovariant_update hq hr L κ τ pitch rhsU 0, rawCovariant_update hq hr L κ τ pitch rhsV 1,
    transverseCurl_add_gradient]

end

end GarrenBoozer.NearAxis
