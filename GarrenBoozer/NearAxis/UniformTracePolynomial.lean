import GarrenBoozer.NearAxis.UniformAmplitude
import GarrenBoozer.Foundations.CompactSpatialVariations

namespace GarrenBoozer.NearAxis

open MvPolynomial Set
open scoped BigOperators

private noncomputable def transverseDegreeIndices (n : ℕ) : Finset (Fin 2 →₀ ℕ) := by
  classical
  exact ((Finset.range (n+1) ×ˢ Finset.range (n+1)).image
    (fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2)).filter (fun a => a.degree ≤ n)

private theorem mem_transverseDegreeIndices {n : ℕ} {a : Fin 2 →₀ ℕ} :
    a ∈ transverseDegreeIndices n ↔ a.degree ≤ n := by
  classical
  simp only [transverseDegreeIndices, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  apply Finset.mem_image.mpr
  refine ⟨(a 0,a 1),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finsupp.le_degree 0 a).trans h))
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finsupp.le_degree 1 a).trans h))
  · ext i
    fin_cases i <;> simp

variable {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]

/-- Assemble one polynomial over the ring of twice differentiable
uniform angular traces from traces of its coefficients. Evaluation
recovers the actual polynomial throughout the parameter neighborhood. -/
theorem exists_uniformTracePolynomial {s : Set ℝ} {δ : ℝ}
    (hs : IsOpen s) (hδ : δ ∈ s) (n : ℕ) (P : ℝ → Θ → DiskPolynomial ℂ)
    (hDeg : ∀ t ∈ s, ∀ θ, (P t θ).totalDegree ≤ n)
    (hCoeff : ∀ a : Fin 2 →₀ ℕ, a.degree ≤ n →
      ∃ F : ℝ → C(Θ,ℂ), ContDiffOn ℝ 2 F s ∧ ∀ t ∈ s, ∀ θ, F t θ = (P t θ).coeff a) :
    ∃ q : DiskPolynomial (uniformTraceFunctions (X := Θ) δ), q.totalDegree ≤ n ∧
      ∀ t ∈ s, ∀ θ, MvPolynomial.map (parameterTraceEvaluation δ t θ) q = P t θ := by
  classical
  let E := transverseDegreeIndices n
  let c (a : Fin 2 →₀ ℕ) : uniformTraceFunctions (X := Θ) δ :=
    if ha : a.degree ≤ n then
      ⟨(hCoeff a ha).choose,(hCoeff a ha).choose_spec.1.contDiffAt (hs.mem_nhds hδ)⟩ else 0
  let q := ∑ a ∈ E, monomial a (c a)
  have hq (a : Fin 2 →₀ ℕ) : q.coeff a = if a ∈ E then c a else 0 := by
    change (∑ j ∈ E, monomial j (c j)).coeff a = _
    rw [coeff_sum]
    simp [coeff_monomial, eq_comm]
  refine ⟨q, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro a ha
    exact (totalDegree_monomial_le a (c a)).trans
      (mem_transverseDegreeIndices.mp ha)
  · intro t ht θ
    ext a
    rw [coeff_map,hq]
    by_cases ha : a ∈ E
    · rw [ite_eq_left ha]
      have ha' := mem_transverseDegreeIndices.mp ha
      change parameterTraceEvaluation δ t θ (c a) = _
      rw [show c a = ⟨(hCoeff a ha').choose,
        (hCoeff a ha').choose_spec.1.contDiffAt (hs.mem_nhds hδ)⟩ by simp [c,ha']]
      exact (hCoeff a ha').choose_spec.2 t ht θ
    · rw [ite_eq_right ha,map_zero]
      by_contra hne
      have hm : a ∈ (P t θ).support := mem_support_iff.mpr (Ne.symm hne)
      exact ha (mem_transverseDegreeIndices.mpr ((le_totalDegree hm).trans (hDeg t ht θ)))

/-- Real physical Taylor coefficients can be assembled in the same
complex coefficient ring used for Fourier projection. -/
theorem exists_uniformTracePolynomial_of_real_coefficients {s : Set ℝ} {δ : ℝ}
    (hs : IsOpen s) (hδ : δ ∈ s) (n : ℕ) (P : ℝ → Θ → DiskPolynomial ℝ)
    (hDeg : ∀ t ∈ s, ∀ θ, (P t θ).totalDegree ≤ n)
    (hCoeff : ∀ a : Fin 2 →₀ ℕ, a.degree ≤ n →
      ∃ F : ℝ → C(Θ,ℝ), ContDiffOn ℝ 2 F s ∧ ∀ t ∈ s, ∀ θ, F t θ = (P t θ).coeff a) :
    ∃ q : DiskPolynomial (uniformTraceFunctions (X := Θ) δ), q.totalDegree ≤ n ∧
      ∀ t ∈ s, ∀ θ,
        MvPolynomial.map (parameterTraceEvaluation δ t θ) q = MvPolynomial.map Complex.ofRealHom (P t θ) := by
  apply exists_uniformTracePolynomial hs hδ n _
  · intro t ht θ
    have hLe : (MvPolynomial.map Complex.ofRealHom (P t θ)).totalDegree ≤ (P t θ).totalDegree :=
      Finset.sup_mono (support_map_subset _ _)
    exact hLe.trans (hDeg t ht θ)
  · intro a ha
    obtain ⟨F,hF,hFeq⟩ := hCoeff a ha
    let L := compactTracePostcompose (K := Θ) Complex.ofRealCLM
    refine ⟨L ∘ F,L.contDiff.comp_contDiffOn hF,?_⟩
    intro t ht θ
    rw [coeff_map]
    change compactTracePostcompose Complex.ofRealCLM (F t) θ = _
    rw [compactTracePostcompose_apply,hFeq t ht]
    rfl

/-- A construction from angular data presented on the real cover.
The existence of the coefficient traces supplies the required periodicity. -/
theorem exists_uniformTracePolynomial_of_circle_coefficients {T : ℝ} [Fact (0 < T)]
    {s : Set ℝ} {δ : ℝ} (hs : IsOpen s) (hδ : δ ∈ s) (n : ℕ) (P : ℝ → ℝ → DiskPolynomial ℝ)
    (hDeg : ∀ t ∈ s, ∀ φ, (P t φ).totalDegree ≤ n)
    (hCoeff : ∀ a : Fin 2 →₀ ℕ, a.degree ≤ n →
      ∃ F : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 F s ∧
        ∀ t ∈ s, ∀ φ : ℝ, F t (φ : AddCircle T) = (P t φ).coeff a) :
    ∃ q : DiskPolynomial (uniformTraceFunctions (X := AddCircle T) δ), q.totalDegree ≤ n ∧
      ∀ t ∈ s, ∀ φ : ℝ,
        MvPolynomial.map (parameterTraceEvaluation δ t (φ : AddCircle T)) q =
          MvPolynomial.map Complex.ofRealHom (P t φ) := by
  classical
  let rep (θ : AddCircle T) : ℝ := (QuotientAddGroup.mk_surjective θ).choose
  have hRep (θ : AddCircle T) : (rep θ : AddCircle T) = θ :=
    (QuotientAddGroup.mk_surjective θ).choose_spec
  let Q (t : ℝ) (θ : AddCircle T) := P t (rep θ)
  obtain ⟨q,hq,hqeq⟩ := exists_uniformTracePolynomial_of_real_coefficients hs hδ n Q
    (fun t ht θ => hDeg t ht (rep θ)) (by
      intro a ha
      obtain ⟨F,hF,hFeq⟩ := hCoeff a ha
      refine ⟨F,hF,?_⟩
      intro t ht θ
      exact (congrArg (F t) (hRep θ).symm).trans (hFeq t ht (rep θ)))
  refine ⟨q,hq,?_⟩
  intro t ht φ
  rw [hqeq t ht]
  congr 1
  ext a
  by_cases ha : a.degree ≤ n
  · obtain ⟨F,_,hFeq⟩ := hCoeff a ha
    change (P t (rep (φ : AddCircle T))).coeff a = (P t φ).coeff a
    rw [← hFeq t ht (rep (φ : AddCircle T)), hRep, hFeq t ht φ]
  · exact (coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt (hDeg t ht _) (Nat.lt_of_not_ge ha))).trans
      (coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt (hDeg t ht φ) (Nat.lt_of_not_ge ha))).symm

end GarrenBoozer.NearAxis
