import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The radial quotient in the transverse covariant rows requires only a
second-order Peano expansion of a flux profile on the physical half-interval. -/

namespace GarrenBoozer.NearAxis

open Filter Set Asymptotics
open scoped Topology

theorem fluxRatio_littleO {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ 2 f (Icc 0 a)) (h0 : f 0 = 0) :
    (fun q ↦ f q / q - iteratedDerivWithin 1 f (Icc 0 a) 0 -
        (iteratedDerivWithin 2 f (Icc 0 a) 0 / 2) * q)
      =o[𝓝[Ioc 0 a] 0] (fun q ↦ q) := by
  let b₁ := iteratedDerivWithin 1 f (Icc 0 a) 0
  let b₂ := iteratedDerivWithin 2 f (Icc 0 a) 0 / 2
  have hT := taylor_isLittleO (n := 2) (convex_Icc (0 : ℝ) a) ⟨le_rfl, ha.le⟩ hf
  have hT' := hT.mono (nhdsWithin_mono (0 : ℝ) Ioc_subset_Icc_self)
  have hq : ∀ᶠ q : ℝ in 𝓝[Ioc 0 a] 0, q ≠ 0 :=
    Filter.Eventually.mono self_mem_nhdsWithin (fun _ (h : _ ∈ Ioc 0 a) ↦ ne_of_gt h.1)
  have hc : (fun q : ℝ ↦ q * (f q / q - b₁ - b₂ * q))
      =ᶠ[𝓝[Ioc 0 a] 0] (fun q ↦ f q - taylorWithinEval f 2 (Icc 0 a) 0 q) := by
    filter_upwards [hq] with q hq₀
    simp [taylor_within_apply, b₁, b₂, h0, smul_eq_mul]
    field_simp [hq₀]
    ring
  have hR : (fun q : ℝ ↦ q * (f q / q - b₁ - b₂ * q))
      =o[𝓝[Ioc 0 a] 0] (fun q ↦ q ^ 2) := by
    simpa using hT'.congr' hc.symm (EventuallyEq.rfl)
  have hdiv := (isLittleO_mul_iff_isLittleO_div hq).mp hR
  refine hdiv.congr' EventuallyEq.rfl ?_
  filter_upwards [hq] with q hq₀
  field_simp [hq₀]

end GarrenBoozer.NearAxis
