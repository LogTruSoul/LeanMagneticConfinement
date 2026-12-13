import GarrenBoozer.NearAxis.RetainedGeometricJet
import GarrenBoozer.NearAxis.TriangularRecurrence
import GarrenBoozer.NearAxis.ClosedCovariantRows

namespace GarrenBoozer.NearAxis

open MvPolynomial

variable {K : Type*} [CommRing K]

/-- Retain shape through cubic order and the original toroidal data.
The dropped shape can still enter the two raw cubic covariant rows
through its longitudinal gradient. -/
noncomputable def DiskJetData.truncateShapeCubic (q : DiskJetData K) : DiskJetData K :=
  ⟨fun i => truncate 3 (q.shape i),q.toroidal⟩

theorem DiskJetData.truncateShapeCubic_vanishesBelow {q : DiskJetData K} (hq : q.VanishesBelow 1) :
    q.truncateShapeCubic.VanishesBelow 1 := by
  intro i
  refine ⟨?_,(hq i).2⟩
  intro j hj
  change (truncate 3 (q.shape i)).coeff j = 0
  simp [coeff_truncate,(hq i).1 j hj]

/-- The exact fourth-order shape drops out after the cubic covariant
curl is taken. The other retained rows follow at their original orders. -/
theorem retainedGeometricJet_of_raw_rows {q : DiskJetData K} (hq : q.VanishesBelow 1)
    (L κ τ : K) (pitch J S A C : DiskPolynomial K)
    (hJ : JetEq 2 (q.rawJacobian L κ τ J) 0)
    (hS : JetEq 3 (q.rawMetric L κ τ pitch S) 0)
    (hA : JetEq 3 (q.rawCovariant L κ τ pitch A 0) 0)
    (hC : JetEq 3 (q.rawCovariant L κ τ pitch C 1) 0) :
    (⟨q.truncateShapeCubic,L,κ,τ,pitch,A,C,S,J⟩ : RetainedGeometricJet K).Compatible := by
  let u := q.truncateShapeCubic
  let v : DiskJetData K := ⟨fun i => q.shape i-u.shape i,0⟩
  have hv : v.VanishesBelow 4 := by
    intro i
    refine ⟨?_,VanishesBelow.zero 4⟩
    intro a ha
    change (q.shape i-truncate 3 (q.shape i)).coeff a = 0
    simp [coeff_truncate, (by omega : a.degree ≤ 3)]
  have he : u+v = q := by
    have hShape : (u+v).shape = q.shape := by
      funext i
      change u.shape i + (q.shape i-u.shape i) = _
      abel
    have hTor : (u+v).toroidal = q.toroidal := by
      funext i
      change q.toroidal i+0 = _
      simp
    exact congrArg₂ DiskJetData.mk hShape hTor
  have hu : u.VanishesBelow 1 := DiskJetData.truncateShapeCubic_vanishesBelow hq
  have hvJ := u.rawJacobian_ignoreHigher v hv L κ τ J
  have hvS := u.rawMetric_ignoreHigher v hv L κ τ pitch S
  have hvA := u.rawCovariant_ignoreHigher v hu hv L κ τ pitch A 0
  have hvC := u.rawCovariant_ignoreHigher v hu hv L κ τ pitch C 1
  have hA₃ : homogeneousComponent 3 ((u+v).rawCovariant L κ τ pitch A 0) = 0 := by
    rw [he, hA.homogeneous_eq le_rfl, map_zero]
  have hC₃ : homogeneousComponent 3 ((u+v).rawCovariant L κ τ pitch C 1) = 0 := by
    rw [he, hC.homogeneous_eq le_rfl, map_zero]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a ha
    rw [he] at hvA
    exact (hvA a ha).symm.trans (hA a (by omega))
  · intro a ha
    rw [he] at hvC
    exact (hvC a ha).symm.trans (hC a (by omega))
  · intro a ha
    rw [he] at hvS
    exact (hvS a ha).symm.trans (hS a ha)
  · intro a ha
    rw [he] at hvJ
    exact (hvJ a ha).symm.trans (hJ a ha)
  · exact retainedCurl_of_rawRows hu hv L κ τ pitch A C hA₃ hC₃

/-- Changing the polynomial representatives of the scalar targets
preserves the retained geometry whenever the required coefficients agree. -/
theorem RetainedGeometricJet.Compatible.replaceTargets {q : RetainedGeometricJet K}
    (h : q.Compatible) (J S A C : DiskPolynomial K)
    (hJ : JetEq 2 J q.jacobian) (hS : JetEq 3 S q.metric)
    (hA : JetEq 3 A q.covariantU) (hC : JetEq 3 C q.covariantV) :
    ({q with jacobian := J, metric := S, covariantU := A, covariantV := C} : RetainedGeometricJet K).Compatible := by
  obtain ⟨hA₀,hC₀,hS₀,hJ₀,hCurl⟩ := h
  have hMatch (U U₀ : DiskPolynomial K) (i : Fin 2) (hU : JetEq 3 U U₀) :
      JetEq 3 (q.data.rawCovariant q.speed q.curvature q.torsion q.pitch U i)
        (q.data.rawCovariant q.speed q.curvature q.torsion q.pitch U₀ i) := by
    intro j hj
    simp only [DiskJetData.rawCovariant,coeff_sub,hU j hj]
  have hA' := hMatch A q.covariantU 0 hA
  have hC' := hMatch C q.covariantV 1 hC
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj
    exact (hA' j (by omega)).trans (hA₀ j hj)
  · intro j hj
    exact (hC' j (by omega)).trans (hC₀ j hj)
  · intro j hj
    simpa only [DiskJetData.rawMetric,coeff_sub,hS j hj] using hS₀ j hj
  · intro j hj
    simpa only [DiskJetData.rawJacobian,coeff_sub,hJ j hj] using hJ₀ j hj
  · change q.data.curlRow 3 q.speed q.curvature q.torsion q.pitch A C = 0
    rw [DiskJetData.curlRow,hA'.homogeneous_eq le_rfl,hC'.homogeneous_eq le_rfl]
    exact hCurl

end GarrenBoozer.NearAxis
