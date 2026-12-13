import GarrenBoozer.Foundations.CompactTraceChain
import GarrenBoozer.NearAxis.FrenetFromCurve
import Mathlib.Topology.Instances.AddCircle.Defs

namespace GarrenBoozer.NearAxis

open Geometry Matrix Set

private def frenetFrameSlope (p : (ℝ × ℝ × ℝ) × (Fin 3 → Vec3 ℝ)) : Fin 3 → Vec3 ℝ :=
  let a := p.1.1*p.1.2.1
  let b := p.1.1*p.1.2.2
  let F := p.2
  ![b • F 1 - a • F 2, (-p.1.1*p.1.2.2) • F 0, a • F 0]

private theorem contDiff_frenetFrameSlope (n : WithTop ℕ∞) : ContDiff ℝ n frenetFrameSlope := by
  let E := (ℝ × ℝ × ℝ) × (Fin 3 → Vec3 ℝ)
  have hParam : ContDiff ℝ n (Prod.fst : E → ℝ × ℝ × ℝ) := contDiff_fst
  have hFrame : ContDiff ℝ n (Prod.snd : E → Fin 3 → Vec3 ℝ) := contDiff_snd
  have ha := hParam.fst.mul hParam.snd.fst
  have hb := hParam.fst.mul hParam.snd.snd
  have hf := contDiff_pi.mp hFrame
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (hb.smul (hf 1)).sub (ha.smul (hf 2))
  · exact (hParam.fst.neg.mul hParam.snd.snd).smul (hf 0)
  · exact ha.smul (hf 0)

/-- The toroidal derivative of the actual moving frame has a uniform
parameter trace. It is computed from the Frenet equations using the
same speed, curvature, torsion and frame traces as the geometric rows. -/
theorem axisFrameDerivativeTrace_of_invariants {T : ℝ} [Fact (0 < T)] {s : Set ℝ}
    {γ : ℝ → ℝ → Vec3 ℝ} {I : ℝ → C(AddCircle T,ℝ × ℝ × ℝ)}
    {F : ℝ → C(AddCircle T,Fin 3 → Vec3 ℝ)}
    (hs : IsOpen s)
    (hI : ContDiffOn ℝ 2 I s) (hF : ContDiffOn ℝ 2 F s)
    (hIeq : ∀ δ ∈ s, ∀ t : ℝ, I δ (t : AddCircle T) =
      (curveAxisSpeed (γ δ) t,curveAxisCurvature (γ δ) t,curveAxisTorsion (γ δ) t))
    (hFeq : ∀ δ ∈ s, ∀ t : ℝ, F δ (t : AddCircle T) =
      ![curveAxisNormal (γ δ) t,curveAxisBinormal (γ δ) t,curveAxisTangent (γ δ) t])
    (hγ : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ 3 (γ δ) t)
    (hSpeed : ∀ δ ∈ s, ∀ t, 0 < deriv (γ δ) t ⬝ᵥ deriv (γ δ) t)
    (hCurv : ∀ δ ∈ s, ∀ t, 0 < deriv (curveAxisTangent (γ δ)) t ⬝ᵥ
      deriv (curveAxisTangent (γ δ)) t) :
    ∃ A : ℝ → C(AddCircle T,Fin 3 → Vec3 ℝ), ContDiffOn ℝ 2 A s ∧
      ∀ δ ∈ s, ∀ t : ℝ, ∀ i, HasDerivAt
        (fun z => ![curveAxisNormal (γ δ) z,curveAxisBinormal (γ δ) z,
          curveAxisTangent (γ δ) z] i) (A δ (t : AddCircle T) i) t := by
  obtain ⟨A,hA,hAeq⟩ := exists_contDiffOn_compactTrace_chain hs frenetFrameSlope
    (ContDiffOn.compactTrace_prodMk hI hF) (fun _ _ _ => (contDiff_frenetFrameSlope 2).contDiffAt)
  refine ⟨A,hA,?_⟩
  intro δ hδ t i
  rw [hAeq δ hδ, ContinuousMap.prod_eval, hIeq δ hδ, hFeq δ hδ]
  obtain ⟨_,_,_,hT,hN,hB⟩ := curveAxisFrenet_of_contDiff t (hγ δ hδ t)
    (hSpeed δ hδ t) (hCurv δ hδ t)
  fin_cases i
  · exact hN
  · exact hB
  · exact hT

end GarrenBoozer.NearAxis
