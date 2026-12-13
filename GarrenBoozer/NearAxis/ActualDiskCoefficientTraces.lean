import GarrenBoozer.NearAxis.AxisInvariantTraces
import GarrenBoozer.NearAxis.FrameDerivativeTrace
import GarrenBoozer.NearAxis.OffsetDerivativeTraces
import GarrenBoozer.NearAxis.DiskTaylorTraces

namespace GarrenBoozer.NearAxis

open Geometry Set

/-- The coefficients of the actual shape and toroidal jet polynomials
inherit the chart's two parameter derivatives in the uniform angular norm.
The shape has spatial order four and the toroidal data use one derivative
of that same chart. -/
theorem actualDiskCoefficientTraces_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {n : ℕ} {X : ℝ → Vec3 ℝ → Vec3 ℝ}
    (hs : IsOpen s) (h : CompactSpatialDerivativeTraces K s n X) (hn : 4 ≤ n)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => X δ (T • basisPhi + z)) =ᶠ[nhds (transverseSlice t 0)] X δ)
    (hSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ 4 (X δ) (transverseSlice t 0))
    (hSpeed : ∀ δ ∈ s, ∀ t, 0 <
      deriv (diskAxisCurve (X δ)) t ⬝ᵥ deriv (diskAxisCurve (X δ)) t)
    (hCurv : ∀ δ ∈ s, ∀ t, 0 < deriv (curveAxisTangent (diskAxisCurve (X δ))) t ⬝ᵥ
      deriv (curveAxisTangent (diskAxisCurve (X δ))) t) :
    let γ δ := diskAxisCurve (X δ)
    let frame δ t := ![curveAxisNormal (γ δ) t,curveAxisBinormal (γ δ) t,curveAxisTangent (γ δ) t]
    let q δ t := actualDiskJetData (physicalFrameOffsets (X δ) (γ δ) (frame δ)) t
    ∀ i : Fin 3, ∀ a : Fin 2 →₀ ℕ,
      (∃ A : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 A s ∧
        ∀ δ ∈ s, ∀ t : ℝ, A δ (t : AddCircle T) = ((q δ t).shape i).coeff a) ∧
      (∃ B : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 B s ∧
        ∀ δ ∈ s, ∀ t : ℝ, B δ (t : AddCircle T) = ((q δ t).toroidal i).coeff a) := by
  intro γ frame q i a
  have hSlice₃ (δ : ℝ) (hδ : δ ∈ s) (t : ℝ) :
      ContDiffAt ℝ 3 (X δ) (transverseSlice t 0) := (hSlice δ hδ t).of_le (by norm_num)
  have hγ (δ : ℝ) (hδ : δ ∈ s) (t : ℝ) : ContDiffAt ℝ 3 (γ δ) t :=
    contDiffAt_diskAxisCurve (hSlice₃ δ hδ t)
  have hγ' (δ : ℝ) (hδ : δ ∈ s) (t : ℝ) : HasDerivAt (γ δ) (deriv (γ δ) t) t :=
    ((hγ δ hδ t).differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨I,hI,hIeq⟩ := axisInvariantTrace_of_compactFamily hs h
    ((by norm_num : 3 ≤ 4).trans hn) hK hSlice₃ hPer hSpeed hCurv
  obtain ⟨F,hF,hFeq⟩ := axisFrameTrace_of_compactFamily hs h
    ((by norm_num : 2 ≤ 4).trans hn) hK hSlice₃ hPer hSpeed hCurv
  obtain ⟨F',hF',hFrame'⟩ := axisFrameDerivativeTrace_of_invariants hs hI hF hIeq hFeq hγ hSpeed hCurv
  let f δ := physicalFrameOffsets (X δ) (γ δ) (frame δ)
  have hZero (δ : ℝ) (hδ : δ ∈ s) (t : ℝ) : (q δ t).VanishesBelow 1 :=
    diskAxisJetData_vanishesBelow (frame δ) t ((hSlice δ hδ t).differentiableAt (by norm_num))
      (fun j => (hFrame' δ hδ t j).differentiableAt)
  constructor
  · change ∃ A : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 A s ∧
      ∀ δ ∈ s, ∀ t : ℝ, A δ (t : AddCircle T) = (diskTaylor (meridionalOffsets (f δ) t i) 4).coeff a
    apply diskTaylorCoefficientTrace_of_derivativeTraces
    intro k hk v
    by_cases hk₀ : k = 0
    · subst k
      refine ⟨0,contDiffOn_const,?_⟩
      intro δ hδ t
      change 0 = meridionalOffsets (f δ) t i 0
      rw [← diskTaylor_coeff_zero (meridionalOffsets (f δ) t i) 4]
      exact ((hZero δ hδ t i).1 0 (by simp)).symm
    · exact offsetDerivativeTrace_of_compactFamily hs h k (hk.trans hn) hk₀ hK hPer
        (fun δ hδ t => (hSlice δ hδ t).of_le (by exact_mod_cast hk)) γ frame hF hFeq i
        (fun j => Pi.single (v j) 1)
  · change ∃ B : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 B s ∧
      ∀ δ ∈ s, ∀ t : ℝ,
        B δ (t : AddCircle T) = (diskTaylor (meridionalOffsetsToroidal (f δ) t i) 3).coeff a
    apply diskTaylorCoefficientTrace_of_derivativeTraces
    intro k hk v
    by_cases hk₀ : k = 0
    · subst k
      refine ⟨0,contDiffOn_const,?_⟩
      intro δ hδ t
      change 0 = meridionalOffsetsToroidal (f δ) t i 0
      rw [← diskTaylor_coeff_zero (meridionalOffsetsToroidal (f δ) t i) 3]
      exact ((hZero δ hδ t i).2 0 (by simp)).symm
    · have hk' : k+1 ≤ 4 := Nat.succ_le_succ hk
      exact offsetToroidalDerivativeTrace_of_compactFamily hs h k (hk'.trans hn) hk₀ hK hPer
        (fun δ hδ t => (hSlice δ hδ t).of_le (by exact_mod_cast hk')) γ frame hγ'
        hF hF' hFeq hFrame' i (fun j => Pi.single (v j) 1)

end GarrenBoozer.NearAxis
