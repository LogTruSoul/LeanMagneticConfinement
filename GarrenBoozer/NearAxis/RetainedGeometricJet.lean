import GarrenBoozer.NearAxis.EvaluatorNaturality
import GarrenBoozer.NearAxis.ScalarRestriction

/-! The geometric jet through cubic order with its last longitudinal
gradient eliminated. Keeping the inputs together allows the same
residuals to be projected at first and second parameter orders. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

structure RetainedGeometricJet (R : Type*) [CommRing R] where
  data : DiskJetData R
  speed : R
  curvature : R
  torsion : R
  pitch : DiskPolynomial R
  covariantU : DiskPolynomial R
  covariantV : DiskPolynomial R
  metric : DiskPolynomial R
  jacobian : DiskPolynomial R

namespace RetainedGeometricJet

variable {R S : Type*} [CommRing R] [CommRing S]

def Compatible (q : RetainedGeometricJet R) : Prop :=
  let r := q.data
  let L := q.speed
  let κ := q.curvature
  let τ := q.torsion
  JetEq 2 (r.rawCovariant L κ τ q.pitch q.covariantU 0) 0 ∧
  JetEq 2 (r.rawCovariant L κ τ q.pitch q.covariantV 1) 0 ∧
  JetEq 3 (r.rawMetric L κ τ q.pitch q.metric) 0 ∧
  JetEq 2 (r.rawJacobian L κ τ q.jacobian) 0 ∧
  r.curlRow 3 L κ τ q.pitch q.covariantU q.covariantV = 0

def map (f : R →+* S) (q : RetainedGeometricJet R) : RetainedGeometricJet S :=
  ⟨q.data.map f, f q.speed, f q.curvature, f q.torsion, MvPolynomial.map f q.pitch,
    MvPolynomial.map f q.covariantU, MvPolynomial.map f q.covariantV,
    MvPolynomial.map f q.metric, MvPolynomial.map f q.jacobian⟩

theorem Compatible.map {q : RetainedGeometricJet R} (h : q.Compatible) (f : R →+* S) :
    (q.map f).Compatible := by
  obtain ⟨hA, hC, hS, hJ, hCurl⟩ := h
  exact ⟨by simpa only [RetainedGeometricJet.map, DiskJetData.map_rawCovariant, map_zero] using hA.map f,
    by simpa only [RetainedGeometricJet.map, DiskJetData.map_rawCovariant, map_zero] using hC.map f,
    by simpa only [RetainedGeometricJet.map, DiskJetData.map_rawMetric, map_zero] using hS.map f,
    by simpa only [RetainedGeometricJet.map, DiskJetData.map_rawJacobian, map_zero] using hJ.map f,
    by simpa only [RetainedGeometricJet.map, map_diskCurlRow, map_zero] using congrArg (MvPolynomial.map f) hCurl⟩

theorem compatible_of_map {q : RetainedGeometricJet R} (f : R →+* S)
    (hf : Function.Injective f) (h : (q.map f).Compatible) : q.Compatible := by
  obtain ⟨hA, hC, hS, hJ, hCurl⟩ := h
  refine ⟨jetEq_of_injectiveMap f hf ?_, jetEq_of_injectiveMap f hf ?_,
    jetEq_of_injectiveMap f hf ?_, jetEq_of_injectiveMap f hf ?_, ?_⟩
  · simpa only [map, DiskJetData.map_rawCovariant, map_zero] using hA
  · simpa only [map, DiskJetData.map_rawCovariant, map_zero] using hC
  · simpa only [map, DiskJetData.map_rawMetric, map_zero] using hS
  · simpa only [map, DiskJetData.map_rawJacobian, map_zero] using hJ
  · apply MvPolynomial.map_injective f hf
    simpa only [map, map_diskCurlRow, map_zero] using hCurl

structure CoefficientsIn (q : RetainedGeometricJet R) (A : Subring R) : Prop where
  shape : ∀ i a, (q.data.shape i).coeff a ∈ A
  angularShape : ∀ i a, (q.data.toroidal i).coeff a ∈ A
  speed : q.speed ∈ A
  curvature : q.curvature ∈ A
  torsion : q.torsion ∈ A
  pitch : ∀ a, q.pitch.coeff a ∈ A
  covariantU : ∀ a, q.covariantU.coeff a ∈ A
  covariantV : ∀ a, q.covariantV.coeff a ∈ A
  metric : ∀ a, q.metric.coeff a ∈ A
  jacobian : ∀ a, q.jacobian.coeff a ∈ A

def restrict (q : RetainedGeometricJet R) (A : Subring R) (h : q.CoefficientsIn A) :
    RetainedGeometricJet A :=
  ⟨q.data.restrictScalars A h.shape h.angularShape, ⟨q.speed, h.speed⟩, ⟨q.curvature, h.curvature⟩,
    ⟨q.torsion, h.torsion⟩, restrictPolynomialScalars A q.pitch h.pitch,
    restrictPolynomialScalars A q.covariantU h.covariantU, restrictPolynomialScalars A q.covariantV h.covariantV,
    restrictPolynomialScalars A q.metric h.metric, restrictPolynomialScalars A q.jacobian h.jacobian⟩

@[simp] theorem map_restrict (q : RetainedGeometricJet R) (A : Subring R) (h : q.CoefficientsIn A) :
    (q.restrict A h).map A.subtype = q := by
  have hdata := DiskJetData.map_restrictScalars A q.data h.shape h.angularShape
  simp only [map, restrict, hdata, map_restrictPolynomialScalars]
  cases q
  rfl

theorem Compatible.restrict {q : RetainedGeometricJet R} (h : q.Compatible) (A : Subring R)
    (hc : q.CoefficientsIn A) : (q.restrict A hc).Compatible :=
  compatible_of_map A.subtype Subtype.val_injective (by simpa only [map_restrict] using h)

end RetainedGeometricJet

end

end GarrenBoozer.NearAxis
