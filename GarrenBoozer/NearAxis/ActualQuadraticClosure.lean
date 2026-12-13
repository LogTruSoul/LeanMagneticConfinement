import GarrenBoozer.NearAxis.ClosureCoefficients
import GarrenBoozer.NearAxis.ClosedCovariantRows
import GarrenBoozer.NearAxis.FrenetOffsetTaylor
import GarrenBoozer.NearAxis.LeadingEllipse
import GarrenBoozer.NearAxis.TriangularUniqueness

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Finsupp Matrix

noncomputable section

/-- Transverse truncation of both the chart shape and its toroidal derivative. -/
def DiskJetData.transverseTruncate {K : Type*} [CommRing K] (q : DiskJetData K) (n : ℕ) : DiskJetData K :=
  ⟨fun i => truncate n (q.shape i),fun i => truncate n (q.toroidal i)⟩

private def offsetRemainder (q r : DiskJetData ℝ) : DiskJetData ℝ :=
  ⟨q.shape-r.shape,q.toroidal-r.toroidal⟩

private theorem add_offsetRemainder (q r : DiskJetData ℝ) : r+offsetRemainder q r = q := by
  apply congrArg₂ DiskJetData.mk <;> change _+(_-_) = _ <;> abel

private theorem transverseTruncate_order {q : DiskJetData ℝ} (h : q.VanishesBelow 1) (n : ℕ) :
    (q.transverseTruncate n).VanishesBelow 1 := by
  intro i
  constructor <;> intro d hd
  · change (truncate n (q.shape i)).coeff d = 0
    simp [coeff_truncate,(h i).1 d hd]
  · change (truncate n (q.toroidal i)).coeff d = 0
    simp [coeff_truncate,(h i).2 d hd]

private theorem transverseTruncate_remainder (q : DiskJetData ℝ) (n : ℕ) :
    (offsetRemainder q (q.transverseTruncate n)).VanishesBelow (n+1) := by
  intro i
  constructor <;> intro d hd
  · change (q.shape i-truncate n (q.shape i)).coeff d = 0
    simp [coeff_truncate,(by omega : d.degree ≤ n)]
  · change (q.toroidal i-truncate n (q.toroidal i)).coeff d = 0
    simp [coeff_truncate,(by omega : d.degree ≤ n)]

private def DiskJetData.binormalParticular (q : DiskJetData ℝ) (k : ℕ) : DiskJetData ℝ :=
  offsetRemainder (q.transverseTruncate (k+2))
    (freeBinormalData k (transverseCoefficient (q.shape 1) (k+2) 0)
      (transverseCoefficient (q.toroidal 1) (k+2) 0))

/-- The quadratic truncation with the pure `u²` term removed from the
binormal shape and its toroidal derivative. -/
def DiskJetData.quadraticParticular (q : DiskJetData ℝ) : DiskJetData ℝ := q.binormalParticular 0

/-- The cubic truncation with the pure `u³` term removed from the
binormal shape and its toroidal derivative. -/
def DiskJetData.cubicParticular (q : DiskJetData ℝ) : DiskJetData ℝ := q.binormalParticular 1

/-- The retained toroidal coefficient is the derivative of the actual
shape coefficient at every transverse order through degree three. -/
theorem hasDerivAt_actualDiskOffsetCoefficient {chart : Vec3 ℝ → Vec3 ℝ}
    {frame : ℝ → Fin 3 → Vec3 ℝ} {φ : ℝ}
    (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hFrame : ∀ t, ∀ i, DifferentiableAt ℝ (fun z => frame z i) t)
    (i : Fin 3) (d : Fin 2 →₀ ℕ) (hd : d.degree ≤ 3) :
    let q := actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame)
    HasDerivAt (fun t => ((q t).shape i).coeff d) (((q φ).toroidal i).coeff d) φ := by
  intro q
  let f := physicalFrameOffsets chart (diskAxisCurve chart) frame
  have he (t : ℝ) : ((q t).shape i).coeff d = (diskTaylor (meridionalOffsets f t i) 3).coeff d := by
    change (diskTaylor (meridionalOffsets f t i) 4).coeff d = _
    rw [← truncate_diskTaylor _ (by decide : 3 ≤ 4),coeff_truncate,ite_eq_left hd]
  rw [show (fun t => ((q t).shape i).coeff d) = _ from funext he]
  exact hasDerivAt_FrenetOffsetTaylor_coeff (φ := φ) i 3 le_rfl hChart hFrame d

/-- At a `C⁴` chart, the toroidal Taylor coefficient of the pure cubic
binormal term is its actual derivative in the original Boozer angle. -/
theorem hasDerivAt_actualCubicBinormalCoefficient
    {chart : Vec3 ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ} {φ : ℝ}
    (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hFrame : ∀ t, ∀ i, DifferentiableAt ℝ (fun z => frame z i) t) :
    let q := actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame)
    HasDerivAt (fun t => transverseCoefficient ((q t).shape 1) 3 0)
      (transverseCoefficient ((q φ).toroidal 1) 3 0) φ :=
  hasDerivAt_actualDiskOffsetCoefficient hChart hFrame 1 _ (by simp [Finsupp.degree_single])

private theorem partial_axis_eq_coeff (p : DiskPolynomial ℝ) (j : Fin 2) :
    (pderiv j p).coeff 0 = p.coeff (single j 1) := by
  simp [coeff_pderiv]

private theorem leadingPolynomial_eq_partials (p : DiskPolynomial ℝ) :
    homogeneousComponent 1 p = C (p.coeff (single 0 1))*uPoly+C (p.coeff (single 1 1))*vPoly := by
  have h := (homogeneousComponent_isHomogeneous 1 p).sum_X_mul_pderiv
  simp only [Fin.sum_univ_two,one_nsmul,← homogeneousComponent_pderiv,homogeneousComponent_zero,
    partial_axis_eq_coeff] at h
  simpa [uPoly,vPoly,mul_comm] using h.symm

private theorem actualBinormalClosureInput_of_rawRows
    {chart : Vec3 ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ} {φ : ℝ}
    (k : ℕ) (hk : k+2 ≤ 3) (a L κ τ w : ℝ) (pitch rhsA rhsC rhsJ : DiskPolynomial ℝ)
    (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hFrame : ∀ t, ∀ j, DifferentiableAt ℝ (fun z => frame z j) t)
    (hL : L ≠ 0) (hP : pitch.coeff 0 = w) (hJ₀ : rhsJ.coeff 0 = L)
    (hRows : let q := actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame) φ
      homogeneousComponent 1 (q.shape 0) = C a*uPoly ∧
      (q.rawJacobian L κ τ rhsJ).coeff 0 = 0 ∧
      JetEq 3 (q.rawCovariant L κ τ pitch rhsA 0) 0 ∧ JetEq 3 (q.rawCovariant L κ τ pitch rhsC 1) 0) :
    let q := actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame)
    let b := transverseCoefficient ((q φ).shape 1) 1 0
    let c := fun t => transverseCoefficient ((q t).shape 1) 0 1
    let h := fun t => transverseCoefficient ((q t).shape 1) (k+2) 0
    let R := (q φ).binormalParticular k
    ∃ rHigh : DiskJetData ℝ, ∃ p : ℝ,
      R.VanishesBelow 1 ∧ rHigh.VanishesBelow (k+3) ∧ c φ ≠ 0 ∧
      (R.partial 0 0).coeff 0 = a ∧ (R.partial 0 1).coeff 0 = b ∧
      (R.partial 1 0).coeff 0 = 0 ∧ (R.partial 1 1).coeff 0 = c φ ∧
      homogeneousComponent 1 (R.fieldLine L κ τ pitch 1) = C p*uPoly+C (deriv c φ-w*b)*vPoly ∧
      homogeneousComponent (k+2) (((R+freeBinormalData k (h φ) (deriv h φ))+rHigh).rawCovariant
        L κ τ pitch rhsA 0) = 0 ∧
      homogeneousComponent (k+2) (((R+freeBinormalData k (h φ) (deriv h φ))+rHigh).rawCovariant
        L κ τ pitch rhsC 1) = 0 := by
  intro q b c h R
  let Q := q φ
  let Q₂ := Q.transverseTruncate (k+2)
  let rHigh := offsetRemainder Q Q₂
  have hOrder : Q.VanishesBelow 1 := diskAxisJetData_vanishesBelow frame φ
    ((hChart φ).differentiableAt (by norm_num)) (hFrame φ)
  have hHigh : rHigh.VanishesBelow (k+3) := transverseTruncate_remainder _ _
  have hDerivH : HasDerivAt h (transverseCoefficient (Q.toroidal 1) (k+2) 0) φ := by
    exact hasDerivAt_actualDiskOffsetCoefficient hChart hFrame 1 _ (by simpa [Finsupp.degree_single] using hk)
  have hDerivC : HasDerivAt c (transverseCoefficient (Q.toroidal 1) 0 1) φ := by
    exact hasDerivAt_actualDiskOffsetCoefficient hChart hFrame 1 _ (by simp [Finsupp.degree_single])
  let free := freeBinormalData k (h φ) (deriv h φ)
  have hFreeOrder : free.VanishesBelow (k+2) := freeBinormalData_order k _ _
  have hfreeEq : free = freeBinormalData k (h φ) (transverseCoefficient (Q.toroidal 1) (k+2) 0) := by
    change freeBinormalData k (h φ) (deriv h φ) = _
    rw [hDerivH.deriv]
  have hR : R = offsetRemainder Q₂ free := by
    change Q.binormalParticular k = _
    rw [hfreeEq]
    rfl
  have hPartOrder : R.VanishesBelow 1 := by
    rw [hR]
    have hcut := transverseTruncate_order hOrder (k+2)
    have hf := hFreeOrder.mono (by omega : 1 ≤ k+2)
    exact fun i => ⟨(hcut i).1.sub (hf i).1,(hcut i).2.sub (hf i).2⟩
  have hSplit : (R+free)+rHigh = Q := by
    have h₁ := add_offsetRemainder Q Q₂
    have h₂ := add_offsetRemainder Q₂ free
    have hCom : R+free = free+R := congrArg₂ DiskJetData.mk
      (_root_.add_comm R.shape free.shape) (_root_.add_comm R.toroidal free.toroidal)
    rw [hCom,hR,h₂]
    exact h₁
  have hSameShape (i : Fin 3) : homogeneousComponent 1 (R.shape i) = homogeneousComponent 1 (Q.shape i) := by
    have he := congrArg (fun z : DiskJetData ℝ => homogeneousComponent 1 (z.shape i)) hSplit
    simpa only [DiskJetData.shape_add,Pi.add_apply,map_add,
      ((hFreeOrder i).1.homogeneousComponent_eq_zero (by omega : 1 < k+2)),
      ((hHigh i).1.homogeneousComponent_eq_zero (by omega : 1 < k+3)),add_zero] using he
  have hSameTor (i : Fin 3) : homogeneousComponent 1 (R.toroidal i) = homogeneousComponent 1 (Q.toroidal i) := by
    have he := congrArg (fun z : DiskJetData ℝ => homogeneousComponent 1 (z.toroidal i)) hSplit
    simpa only [DiskJetData.toroidal_add,Pi.add_apply,map_add,
      ((hFreeOrder i).2.homogeneousComponent_eq_zero (by omega : 1 < k+2)),
      ((hHigh i).2.homogeneousComponent_eq_zero (by omega : 1 < k+3)),add_zero] using he
  have hX : homogeneousComponent 1 (R.shape 0) = C a*uPoly := (hSameShape 0).trans hRows.1
  have hY : homogeneousComponent 1 (R.shape 1) = C b*uPoly+C (c φ)*vPoly := by
    rw [hSameShape,leadingPolynomial_eq_partials]
    simp [b,c,Q,transverseCoefficient]
  let b' := (Q.toroidal 1).coeff (single 0 1)
  have hYφ : homogeneousComponent 1 (R.toroidal 1) = C b'*uPoly+C (deriv c φ)*vPoly := by
    rw [hSameTor,leadingPolynomial_eq_partials,hDerivC.deriv]
    simp [b',transverseCoefficient]
  have hfD := leadingBinormal_fieldLine R L κ τ a b (c φ) b' (deriv c φ) w pitch hP hX hY hYφ
  obtain ⟨hU₀,hV₀⟩ := leadingNormal_axis_partials R a hX
  have hCoeff (j : Fin 2) : (R.partial j 1).coeff 0 = (Q.partial j 1).coeff 0 := by
    have he := DiskJetData.partial_axis_add (q := R+free) (r := rHigh)
      (hHigh.mono (by omega : 2 ≤ k+3)) j 1
    rw [hSplit,DiskJetData.partial_axis_add (hFreeOrder.mono (by omega : 2 ≤ k+2))] at he
    exact he.symm
  have hU₁ : (R.partial 0 1).coeff 0 = b := by
    rw [hCoeff]
    change (pderiv 0 (Q.shape 1)).coeff 0 = _
    simp only [partial_axis_eq_coeff,b,transverseCoefficient,Finsupp.single_zero,add_zero,Q]
  have hV₁ : (R.partial 1 1).coeff 0 = c φ := by
    rw [hCoeff]
    change (pderiv 1 (Q.shape 1)).coeff 0 = _
    simp only [partial_axis_eq_coeff,c,transverseCoefficient,Finsupp.single_zero,zero_add,Q]
  have hInv := leadingBinormal_axis_inverse Q hOrder a L κ τ rhsJ (isUnit_iff_ne_zero.mpr hL)
    hRows.1 hJ₀ hRows.2.1
  rw [← hCoeff 1,hV₁] at hInv
  have hc : c φ ≠ 0 := by intro hz; simp [hz] at hInv
  refine ⟨rHigh,b'+L*τ*a+w*c φ,hPartOrder,hHigh,hc,hU₀,hU₁,hV₀,hV₁,hfD,?_,?_⟩
  · rw [show freeBinormalData k (h φ) (deriv h φ) = free by rfl,hSplit]
    simpa only [map_zero] using hRows.2.2.1.homogeneous_eq hk
  · rw [show freeBinormalData k (h φ) (deriv h φ) = free by rfl,hSplit]
    simpa only [map_zero] using hRows.2.2.2.homogeneous_eq hk

/-- The actual degree-two binormal coefficient and its true toroidal
derivative satisfy the two scalar quadratic curl conditions of the paper.
Only the leading normal coefficient, axis Jacobian and actual covariant
rows enter this extraction. -/
theorem actualQuadraticClosure_of_rawRows
    {chart : Vec3 ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ} {φ : ℝ}
    (a L κ τ w : ℝ) (pitch rhsA rhsC rhsJ : DiskPolynomial ℝ)
    (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hFrame : ∀ t, ∀ j, DifferentiableAt ℝ (fun z => frame z j) t)
    (hL : L ≠ 0) (hw : w ≠ 0) (hP : pitch.coeff 0 = w) (hJ₀ : rhsJ.coeff 0 = L)
    (hRows : let q := actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame) φ
      homogeneousComponent 1 (q.shape 0) = C a*uPoly ∧
      (q.rawJacobian L κ τ rhsJ).coeff 0 = 0 ∧
      JetEq 3 (q.rawCovariant L κ τ pitch rhsA 0) 0 ∧ JetEq 3 (q.rawCovariant L κ τ pitch rhsC 1) 0) :
    let q := actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame)
    let b := transverseCoefficient ((q φ).shape 1) 1 0
    let c := fun t => transverseCoefficient ((q t).shape 1) 0 1
    let h := fun t => transverseCoefficient ((q t).shape 1) 2 0
    let F := (q φ).quadraticParticular.curlRow 2 L κ τ pitch rhsA rhsC
    h φ = transverseCoefficient F 0 1/(2*c φ*w) ∧
      transverseCoefficient F 1 0+2*(c φ*deriv h φ+(2*b*w-deriv c φ)*h φ) = 0 := by
  intro q b c h F
  obtain ⟨r,p,hq,hr,hc,hU₀,hU₁,hV₀,hV₁,hD,hA,hC⟩ :=
    actualBinormalClosureInput_of_rawRows 0 (by decide) a L κ τ w pitch rhsA rhsC rhsJ
      hChart hFrame hL hP hJ₀ hRows
  exact secondShapeClosure_of_rawRows (q φ).quadraticParticular r a b (c φ) (deriv c φ) w
    (h φ) (deriv h φ) p L κ τ pitch rhsA rhsC hq hr
    (mul_ne_zero (mul_ne_zero two_ne_zero hc) hw) hP hU₀ hU₁ hV₀ hV₁ hD hA hC

/-- The actual cubic binormal coefficient and its toroidal derivative
obey the two cubic curl closures. The degree-four longitudinal gradient
is eliminated by the curl of the genuine covariant rows. -/
theorem actualCubicClosure_of_rawRows
    {chart : Vec3 ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ} {φ : ℝ}
    (a L κ τ w : ℝ) (pitch rhsA rhsC rhsJ : DiskPolynomial ℝ)
    (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hFrame : ∀ t, ∀ j, DifferentiableAt ℝ (fun z => frame z j) t)
    (hL : L ≠ 0) (hw : w ≠ 0) (hP : pitch.coeff 0 = w) (hJ₀ : rhsJ.coeff 0 = L)
    (hRows : let q := actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame) φ
      homogeneousComponent 1 (q.shape 0) = C a*uPoly ∧
      (q.rawJacobian L κ τ rhsJ).coeff 0 = 0 ∧
      JetEq 3 (q.rawCovariant L κ τ pitch rhsA 0) 0 ∧ JetEq 3 (q.rawCovariant L κ τ pitch rhsC 1) 0) :
    let q := actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame)
    let b := transverseCoefficient ((q φ).shape 1) 1 0
    let c := fun t => transverseCoefficient ((q t).shape 1) 0 1
    let h := fun t => transverseCoefficient ((q t).shape 1) 3 0
    let F := (q φ).cubicParticular.curlRow 3 L κ τ pitch rhsA rhsC
    h φ = transverseCoefficient F 1 1/(6*c φ*w) ∧
      transverseCoefficient F 2 0+3*(c φ*deriv h φ+(2*b*w-deriv c φ)*h φ) = 0 ∧
        transverseCoefficient F 0 2 = 0 := by
  intro q b c h F
  obtain ⟨r,p,hq,hr,hc,hU₀,hU₁,hV₀,hV₁,hD,hA,hC⟩ :=
    actualBinormalClosureInput_of_rawRows 1 (by decide) a L κ τ w pitch rhsA rhsC rhsJ
      hChart hFrame hL hP hJ₀ hRows
  exact thirdShapeClosure_of_rawRows (q φ).cubicParticular r a b (c φ) (deriv c φ) w
    (h φ) (deriv h φ) p L κ τ pitch rhsA rhsC hq hr
    (mul_ne_zero (mul_ne_zero (by norm_num) hc) hw) hP hU₀ hU₁ hV₀ hV₁ hD hA hC

/-- One coordinate of a homogeneous transverse layer, with its toroidal
coefficient taken from the same shape data. -/
def DiskJetData.homogeneousCoordinate (q : DiskJetData ℝ) (n : ℕ) (i : Fin 3) : DiskJetData ℝ :=
  singleShapeTerm (fun _ => homogeneousComponent n (q.toroidal i)) i (homogeneousComponent n (q.shape i))

private theorem homogeneousCoordinate_order (q : DiskJetData ℝ) (n : ℕ) (i : Fin 3) :
    (q.homogeneousCoordinate n i).VanishesBelow n := by
  intro j
  by_cases h : j = i
  · subst j
    exact ⟨by simpa [DiskJetData.homogeneousCoordinate,singleShapeTerm] using
      vanishesBelow_of_homogeneous (homogeneousComponent_isHomogeneous n (q.shape i)),
      by simpa [DiskJetData.homogeneousCoordinate,singleShapeTerm] using
        vanishesBelow_of_homogeneous (homogeneousComponent_isHomogeneous n (q.toroidal i))⟩
  · simpa [DiskJetData.homogeneousCoordinate,singleShapeTerm,Pi.single_eq_of_ne h] using
      And.intro (VanishesBelow.zero (K := ℝ) n) (VanishesBelow.zero (K := ℝ) n)

private theorem truncate_add_next_component (n : ℕ) (p : DiskPolynomial ℝ) :
    truncate n p+homogeneousComponent (n+1) p = truncate (n+1) p := by
  unfold truncate
  rw [Finset.sum_range_succ _ (n+1)]

private theorem transverseTruncate_succ_shape (q : DiskJetData ℝ) (n : ℕ) :
    ((q.transverseTruncate n+q.homogeneousCoordinate (n+1) 2)+q.homogeneousCoordinate (n+1) 0)+
      q.homogeneousCoordinate (n+1) 1 = q.transverseTruncate (n+1) := by
  apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;>
    simp [DiskJetData.transverseTruncate,DiskJetData.homogeneousCoordinate,singleShapeTerm,
      Pi.add_apply,truncate_add_next_component]

/-- The retained physical rows recover the actual degree-two or
degree-three shape by the ordered triangular solve. The last equation
expresses its binormal term as the zero-`uⁿ⁺¹` primitive plus the
actual free coefficient. -/
theorem transverseShapeRecurrence_of_rawRows (q : DiskJetData ℝ) (n : ℕ) (hn : 0 < n) (hn₂ : n ≤ 2)
    (a L κ τ : ℝ) (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial ℝ)
    (hOrder : q.VanishesBelow 1) (ha : a ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0)
    (hX : homogeneousComponent 1 (q.shape 0) = C a*uPoly)
    (hRows : JetEq 2 (q.rawJacobian L κ τ rhsJ) 0 ∧ JetEq 3 (q.rawMetric L κ τ pitch rhsS) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ pitch rhsA 0) 0 ∧ JetEq 3 (q.rawCovariant L κ τ pitch rhsC 1) 0) :
    let q₀ := q.transverseTruncate n
    let qZ := q₀+q.homogeneousCoordinate (n+1) 2
    let qX := qZ+q.homogeneousCoordinate (n+1) 0
    let A := homogeneousComponent n (q₀.rawCovariant L κ τ pitch rhsA 0)
    let V := homogeneousComponent n (q₀.rawCovariant L κ τ pitch rhsC 1)
    let S := homogeneousComponent (n+1) (qZ.rawMetric L κ τ pitch rhsS)
    let J := homogeneousComponent n (qX.rawJacobian L κ τ rhsJ)
    let Yv := -J*C ((L*a)⁻¹)
    homogeneousComponent (n+1) (q.shape 2) = -(uPoly*A+vPoly*V)*C ((((n+1 : ℕ) : ℝ)*L)⁻¹) ∧
      homogeneousComponent (n+1) (q.shape 0) = S*C ((2*L^2*κ)⁻¹) ∧
      pderiv 1 (homogeneousComponent (n+1) (q.shape 1)) = Yv ∧
      homogeneousComponent (n+1) (q.shape 1) =
        primitiveV Yv+C (transverseCoefficient (q.shape 1) (n+1) 0)*uPoly^(n+1) := by
  intro q₀ qZ qX A V S J Yv
  let Q := q.transverseTruncate (n+1)
  let r := offsetRemainder q Q
  have hr : r.VanishesBelow (n+2) := transverseTruncate_remainder q (n+1)
  have hQ : Q.VanishesBelow 1 := transverseTruncate_order hOrder (n+1)
  have hqQ : Q+r = q := add_offsetRemainder q Q
  have hA := (Q.rawCovariant_ignoreHigher r hQ hr L κ τ pitch rhsA 0).homogeneous_eq le_rfl
  have hV := (Q.rawCovariant_ignoreHigher r hQ hr L κ τ pitch rhsC 1).homogeneous_eq le_rfl
  have hS := (Q.rawMetric_ignoreHigher r hr L κ τ pitch rhsS).homogeneous_eq (le_rfl : n+1 ≤ n+1)
  have hJ := (Q.rawJacobian_ignoreHigher r hr L κ τ rhsJ).homogeneous_eq le_rfl
  rw [hqQ] at hA hV hS hJ
  have hA0 : homogeneousComponent n (Q.rawCovariant L κ τ pitch rhsA 0) = 0 := by
    rw [← hA,hRows.2.2.1.homogeneous_eq (by omega : n ≤ 3),map_zero]
  have hV0 : homogeneousComponent n (Q.rawCovariant L κ τ pitch rhsC 1) = 0 := by
    rw [← hV,hRows.2.2.2.homogeneous_eq (by omega : n ≤ 3),map_zero]
  have hS0 : homogeneousComponent (n+1) (Q.rawMetric L κ τ pitch rhsS) = 0 := by
    rw [← hS,hRows.2.1.homogeneous_eq (by omega : n+1 ≤ 3),map_zero]
  have hJ0 : homogeneousComponent n (Q.rawJacobian L κ τ rhsJ) = 0 := by
    rw [← hJ,hRows.1.homogeneous_eq hn₂,map_zero]
  have hLead : homogeneousComponent 1 (q₀.shape 0) = C a*uPoly := by
    rw [← hX]
    ext d
    by_cases hd : d.degree = 1
    · simp [q₀,DiskJetData.transverseTruncate,coeff_homogeneousComponent,coeff_truncate,hd,(by omega : 1 ≤ n)]
    · simp [coeff_homogeneousComponent,hd]
  obtain ⟨hu,hv⟩ := leadingNormal_axis_partials q₀ a hLead
  let z := q.homogeneousCoordinate (n+1) 2
  let x := q.homogeneousCoordinate (n+1) 0
  let y := q.homogeneousCoordinate (n+1) 1
  have hSplit : ((q₀+z)+x)+y = Q := transverseTruncate_succ_shape q n
  let p := ((q₀+z)+x)+y
  have hPCut : p = Q := hSplit
  have hA₁ : homogeneousComponent n (p.rawCovariant L κ τ pitch rhsA 0) = 0 := hPCut.symm ▸ hA0
  have hC₁ : homogeneousComponent n (p.rawCovariant L κ τ pitch rhsC 1) = 0 := hPCut.symm ▸ hV0
  have hS₁ : homogeneousComponent (n+1) (p.rawMetric L κ τ pitch rhsS) = 0 := hPCut.symm ▸ hS0
  have hJ₁ : homogeneousComponent n (p.rawJacobian L κ τ rhsJ) = 0 := hPCut.symm ▸ hJ0
  have hRec := triangularRecurrence_of_rawRows hn q₀ z x y a L κ τ pitch rhsA rhsC rhsS rhsJ
    (transverseTruncate_order hOrder n) (homogeneousCoordinate_order q _ _) (homogeneousCoordinate_order q _ _)
    (homogeneousCoordinate_order q _ _) (by simp [x,DiskJetData.homogeneousCoordinate,singleShapeTerm])
    (by simp [x,DiskJetData.homogeneousCoordinate,singleShapeTerm])
    (by simp [y,DiskJetData.homogeneousCoordinate,singleShapeTerm])
    (by simp [y,DiskJetData.homogeneousCoordinate,singleShapeTerm])
    (by simp [y,DiskJetData.homogeneousCoordinate,singleShapeTerm]) hu hv
    (mul_ne_zero (by positivity) hL) (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hL)) hκ)
    (mul_ne_zero hL ha) hA₁ hC₁ hS₁ hJ₁
  have hFix (p : DiskPolynomial ℝ) :
      homogeneousComponent (n+1) (homogeneousComponent (n+1) p) = homogeneousComponent (n+1) p :=
    homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _)
  have hZ : homogeneousComponent (n+1) (q.shape 2) = -(uPoly*A+vPoly*V)*C ((((n+1 : ℕ) : ℝ)*L)⁻¹) := by
    simpa [z,DiskJetData.homogeneousCoordinate,singleShapeTerm,hFix,A,V] using hRec.1
  have hN : homogeneousComponent (n+1) (q.shape 0) = S*C ((2*L^2*κ)⁻¹) := by
    simpa [x,DiskJetData.homogeneousCoordinate,singleShapeTerm,hFix,S,qZ,z] using hRec.2.1
  have hY : pderiv 1 (homogeneousComponent (n+1) (q.shape 1)) = Yv := by
    simpa [y,DiskJetData.homogeneousCoordinate,singleShapeTerm,hFix,Yv,J,qX,qZ,x,z] using hRec.2.2
  have hYv : Yv.IsHomogeneous n := by
    dsimp only [Yv,J]
    rw [mul_comm]
    exact (homogeneousComponent_isHomogeneous _ _).neg.C_mul _
  have hPrimitive := primitiveV_with_free_coefficient (homogeneousComponent_isHomogeneous (n+1) (q.shape 1)) hYv hY
  rw [show (uPoly : DiskPolynomial ℝ) = X 0 from rfl,C_mul_X_pow_eq_monomial]
  exact ⟨hZ,hN,hY,by simpa [transverseCoefficient,coeff_homogeneousComponent,Finsupp.degree_single] using hPrimitive⟩

set_option maxHeartbeats 350000 in
private theorem binormalParticular_of_rawRows (q : DiskJetData ℝ) (k : ℕ) (hk : k ≤ 1) (a L κ τ : ℝ)
    (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial ℝ)
    (hOrder : q.VanishesBelow 1) (ha : a ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0)
    (hX : homogeneousComponent 1 (q.shape 0) = C a*uPoly)
    (hRows : JetEq 2 (q.rawJacobian L κ τ rhsJ) 0 ∧ JetEq 3 (q.rawMetric L κ τ pitch rhsS) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ pitch rhsA 0) 0 ∧ JetEq 3 (q.rawCovariant L κ τ pitch rhsC 1) 0) :
    let qX := (q.transverseTruncate (k+1)+q.homogeneousCoordinate (k+2) 2)+q.homogeneousCoordinate (k+2) 0
    let J := homogeneousComponent (k+1) (qX.rawJacobian L κ τ rhsJ)
    homogeneousComponent (k+2) ((q.binormalParticular k).shape 1) = primitiveV (-J*C ((L*a)⁻¹)) := by
  intro qX J
  let h := transverseCoefficient (q.shape 1) (k+2) 0
  have hRec := transverseShapeRecurrence_of_rawRows q (k+1) (Nat.succ_pos k) (by omega) a L κ τ
    pitch rhsA rhsC rhsS rhsJ hOrder ha hL hκ hX hRows
  have hY : homogeneousComponent (k+2) (q.shape 1) = primitiveV (-J*C ((L*a)⁻¹))+C h*uPoly^(k+2) :=
    hRec.2.2.2
  have hCut : homogeneousComponent (k+2) (truncate (k+2) (q.shape 1)) =
      homogeneousComponent (k+2) (q.shape 1) := by
    ext d
    by_cases hd : d.degree = k+2 <;> simp [coeff_homogeneousComponent,coeff_truncate,hd]
  have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
  have hFree : (C h*uPoly^(k+2) : DiskPolynomial ℝ).IsHomogeneous (k+2) := by
    simpa only [one_mul] using (hu.pow (k+2)).C_mul h
  change homogeneousComponent (k+2) (truncate (k+2) (q.shape 1)-C h*uPoly^(k+2)) = _
  rw [map_sub,hCut,homogeneousComponent_eq_self hFree,hY,add_sub_cancel_right]

/-- The particular shape used in the physical quadratic curl is exactly
the degree-two binormal primitive specified in the ordered recurrence. -/
theorem quadraticParticular_binormal_of_rawRows (q : DiskJetData ℝ) (a L κ τ : ℝ)
    (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial ℝ)
    (hOrder : q.VanishesBelow 1) (ha : a ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0)
    (hX : homogeneousComponent 1 (q.shape 0) = C a*uPoly)
    (hRows : JetEq 2 (q.rawJacobian L κ τ rhsJ) 0 ∧ JetEq 3 (q.rawMetric L κ τ pitch rhsS) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ pitch rhsA 0) 0 ∧ JetEq 3 (q.rawCovariant L κ τ pitch rhsC 1) 0) :
    let qX := (q.transverseTruncate 1+q.homogeneousCoordinate 2 2)+q.homogeneousCoordinate 2 0
    let J := homogeneousComponent 1 (qX.rawJacobian L κ τ rhsJ)
    homogeneousComponent 2 (q.quadraticParticular.shape 1) = primitiveV (-J*C ((L*a)⁻¹)) :=
  binormalParticular_of_rawRows q 0 (by decide) a L κ τ pitch rhsA rhsC rhsS rhsJ hOrder ha hL hκ hX hRows

/-- The binormal part used in the cubic curl is the zero-`u³`
primitive of the actual degree-two Jacobian source. -/
theorem cubicParticular_binormal_of_rawRows (q : DiskJetData ℝ) (a L κ τ : ℝ)
    (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial ℝ)
    (hOrder : q.VanishesBelow 1) (ha : a ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0)
    (hX : homogeneousComponent 1 (q.shape 0) = C a*uPoly)
    (hRows : JetEq 2 (q.rawJacobian L κ τ rhsJ) 0 ∧ JetEq 3 (q.rawMetric L κ τ pitch rhsS) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ pitch rhsA 0) 0 ∧ JetEq 3 (q.rawCovariant L κ τ pitch rhsC 1) 0) :
    let qX := (q.transverseTruncate 2+q.homogeneousCoordinate 3 2)+q.homogeneousCoordinate 3 0
    let J := homogeneousComponent 2 (qX.rawJacobian L κ τ rhsJ)
    homogeneousComponent 3 (q.cubicParticular.shape 1) = primitiveV (-J*C ((L*a)⁻¹)) :=
  binormalParticular_of_rawRows q 1 (by decide) a L κ τ pitch rhsA rhsC rhsS rhsJ hOrder ha hL hκ hX hRows

end
end GarrenBoozer.NearAxis
