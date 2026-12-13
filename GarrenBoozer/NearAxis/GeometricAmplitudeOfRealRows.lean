import GarrenBoozer.NearAxis.UniformAmplitude
import GarrenBoozer.NearAxis.ScalarRestriction

namespace GarrenBoozer.NearAxis

open MvPolynomial Set Filter
open scoped Topology

set_option synthInstance.maxHeartbeats 60000 in
/-- Pointwise real Boozer rows transfer to the two-order angular
amplitude ring when the trace polynomials evaluate to the same
physical jets throughout the parameter neighborhood. -/
theorem uniformAmplitude_geometricRows_of_realEvaluations {T : ℝ} [Fact (0 < T)]
    {s : Set ℝ} {δ₀ : ℝ} (hs : IsOpen s) (hδ₀ : δ₀ ∈ s)
    (Q : DiskJetData (uniformTraceFunctions (X := AddCircle T) δ₀))
    (L κ τ : uniformTraceFunctions (X := AddCircle T) δ₀)
    (W : DiskPolynomial (uniformTraceFunctions (X := AddCircle T) δ₀))
    (R : Fin 4 → DiskPolynomial (uniformTraceFunctions (X := AddCircle T) δ₀))
    (q : ℝ → ℝ → DiskJetData ℝ) (l k t : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ → DiskPolynomial ℝ) (r : ℝ → ℝ → Fin 4 → DiskPolynomial ℝ)
    (hEval : ∀ δ ∈ s, ∀ φ : ℝ,
      let f := parameterTraceEvaluation δ₀ δ (φ : AddCircle T)
      Q.map f = (q δ φ).map Complex.ofRealHom ∧
      f L = (l δ φ : ℂ) ∧ f κ = (k δ φ : ℂ) ∧ f τ = (t δ φ : ℂ) ∧
      MvPolynomial.map f W = MvPolynomial.map Complex.ofRealHom (p δ φ) ∧
      ∀ j, MvPolynomial.map f (R j) = MvPolynomial.map Complex.ofRealHom (r δ φ j))
    (hRows : ∀ δ ∈ s, ∀ φ : ℝ,
      JetEq 2 ((q δ φ).rawJacobian (l δ φ) (k δ φ) (t δ φ) (r δ φ 0)) 0 ∧
      JetEq 3 ((q δ φ).rawMetric (l δ φ) (k δ φ) (t δ φ) (p δ φ) (r δ φ 1)) 0 ∧
      JetEq 3 ((q δ φ).rawCovariant (l δ φ) (k δ φ) (t δ φ) (p δ φ) (r δ φ 2) 0) 0 ∧
      JetEq 3 ((q δ φ).rawCovariant (l δ φ) (k δ φ) (t δ φ) (p δ φ) (r δ φ 3) 1) 0) :
    let f := uniformParameterAmplitudeHom (X := AddCircle T) δ₀
    let q := Q.map f
    JetEq 2 (q.rawJacobian (f L) (f κ) (f τ) (MvPolynomial.map f (R 0))) 0 ∧
    JetEq 3 (q.rawMetric (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 1))) 0 ∧
    JetEq 3 (q.rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 2)) 0) 0 ∧
    JetEq 3 (q.rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 3)) 1) 0 := by
  apply uniformAmplitude_geometricRows Q L κ τ W (R 0) (R 1) (R 2) (R 3)
  filter_upwards [hs.mem_nhds hδ₀] with δ hδ θ
  obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
  let f := parameterTraceEvaluation δ₀ δ (φ : AddCircle T)
  obtain ⟨hq,hL,hκ,hτ,hW,hR⟩ := hEval δ hδ φ
  obtain ⟨hJ,hS,hA,hC⟩ := hRows δ hδ φ
  change JetEq 2 ((Q.map f).rawJacobian (f L) (f κ) (f τ) (MvPolynomial.map f (R 0))) 0 ∧
    JetEq 3 ((Q.map f).rawMetric (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 1))) 0 ∧
    JetEq 3 ((Q.map f).rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 2)) 0) 0 ∧
    JetEq 3 ((Q.map f).rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 3)) 1) 0
  rw [hq,hL,hκ,hτ,hW,hR 0,hR 1,hR 2,hR 3]
  exact ⟨by simpa using hJ.map Complex.ofRealHom, by simpa using hS.map Complex.ofRealHom,
    by simpa using hA.map Complex.ofRealHom, by simpa using hC.map Complex.ofRealHom⟩

end GarrenBoozer.NearAxis
