import GarrenBoozer.NearAxis.PhysicalGeometricJets
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace GarrenBoozer.NearAxis

open Geometry Filter Matrix
open scoped Topology

noncomputable section

private theorem hasDerivAt_frameCross {T N : ℝ → Vec3 ℝ} {s : ℝ} {T' N' : Vec3 ℝ}
    (hT : HasDerivAt T T' s) (hN : HasDerivAt N N' s) :
    HasDerivAt (fun t => T t ⨯₃ N t) (T' ⨯₃ N s+T s ⨯₃ N') s := by
  have h₁ (i : Fin 3) : HasDerivAt (fun t => T t i) (T' i) s := hasDerivAt_pi.mp hT i
  have h₂ (i : Fin 3) : HasDerivAt (fun t => N t i) (N' i) s := hasDerivAt_pi.mp hN i
  have hPair (j k : Fin 3) : HasDerivAt (fun t => T t j*N t k-T t k*N t j)
      (T' j*N s k+T s j*N' k-(T' k*N s j+T s k*N' j)) s := by
    change HasDerivAt (((fun t => T t j) * (fun t => N t k)) -
      ((fun t => T t k) * (fun t => N t j))) _ s
    exact ((h₁ j).mul (h₂ k)).sub ((h₁ k).mul (h₂ j))
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [cross_apply, sub_add_sub_comm] using hPair 1 2
  · simpa [cross_apply, sub_add_sub_comm] using hPair 2 0
  · simpa [cross_apply, sub_add_sub_comm] using hPair 0 1

/-- Orientation and orthogonality of the columns in the order used by the
disk recurrence. -/
theorem frenetBasis_orthogonal {T N : Vec3 ℝ}
    (hT : T ⬝ᵥ T = 1) (hN : N ⬝ᵥ N = 1) (hTN : T ⬝ᵥ N = 0) :
    let F := frenetBasisColumns N (T ⨯₃ N) T
    Fᵀ * F = 1 ∧ F.det = 1 := by
  intro F
  let B := T ⨯₃ N
  have hNT : N ⬝ᵥ T = 0 := (dotProduct_comm _ _).trans hTN
  have hB : B ⬝ᵥ B = 1 := by simp only [B, cross_dot_cross, hT, hN, hTN, hNT]; norm_num
  have hR (i : Fin 3) : Fᵀ i = ![N,B,T] i := by
    ext j
    fin_cases i <;> rfl
  constructor
  · ext i j
    change (Fᵀ i ⬝ᵥ Fᵀ j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [hR, hR]
    fin_cases i <;> fin_cases j <;>
      simp [B, hT, hN, hB, hTN, hNT, dot_self_cross, dot_cross_self,
        show B ⬝ᵥ T = 0 from (dotProduct_comm _ _).trans (dot_self_cross _ _),
        show B ⬝ᵥ N = 0 from (dotProduct_comm _ _).trans (dot_cross_self _ _)]
  · have hM : Fᵀ = Matrix.of ![N,B,T] := by ext i j; exact congrFun (hR i) j
    rw [← det_transpose, hM]
    change Matrix.det (![N,B,T] : Matrix (Fin 3) (Fin 3) ℝ) = 1
    rw [← triple_product_eq_det, triple_product_permutation]
    exact hB

private theorem expand_orthogonalFrenet {T N : Vec3 ℝ}
    (hT : T ⬝ᵥ T = 1) (hN : N ⬝ᵥ N = 1) (hTN : T ⬝ᵥ N = 0) (v : Vec3 ℝ) :
    v = (N ⬝ᵥ v) • N + ((T ⨯₃ N) ⬝ᵥ v) • (T ⨯₃ N) + (T ⬝ᵥ v) • T := by
  let F := frenetBasisColumns N (T ⨯₃ N) T
  have hOrth : Fᵀ * F = 1 := (frenetBasis_orthogonal hT hN hTN).1
  have hInv : F * Fᵀ = 1 := mul_eq_one_comm.mp hOrth
  have hExp : F *ᵥ (Fᵀ *ᵥ v) = v := by rw [mulVec_mulVec, hInv, one_mulVec]
  change frenetBasisColumns N (T ⨯₃ N) T *ᵥ (Fᵀ *ᵥ v) = v at hExp
  rw [frenetBasisColumns_mulVec] at hExp
  exact hExp.symm

/-- The remaining Frenet–Serret derivatives follow from a normalized
tangent and principal normal and the derivative of the tangent. The
normal derivative's binormal component is the torsion times the speed. -/
theorem hasDerivAt_frenet_of_unitFrame {T N : ℝ → Vec3 ℝ} {s u : ℝ} {v : Vec3 ℝ}
    (hT : HasDerivAt T (u • N s) s) (hN : HasDerivAt N v s)
    (hTT : ∀ᶠ t in 𝓝 s, T t ⬝ᵥ T t = 1)
    (hNN : ∀ᶠ t in 𝓝 s, N t ⬝ᵥ N t = 1)
    (hTN : ∀ᶠ t in 𝓝 s, T t ⬝ᵥ N t = 0) :
    let B := fun t => T t ⨯₃ N t
    let τL := B s ⬝ᵥ v
    HasDerivAt N (τL • B s-u • T s) s ∧
      HasDerivAt B ((-τL) • N s) s := by
  intro B τL
  have hNv : N s ⬝ᵥ v = 0 := by
    have he : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 s] fun t => N t ⬝ᵥ N t := hNN.mono (fun _ h => h.symm)
    have h := (hasDerivAt_frameDot hN hN).congr_of_eventuallyEq he
    have hp := h.unique (hasDerivAt_const s (1 : ℝ))
    rw [dotProduct_comm v (N s)] at hp
    linarith
  have hTv : T s ⬝ᵥ v = -u := by
    have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 s] fun t => T t ⬝ᵥ N t := hTN.mono (fun _ h => h.symm)
    have h := (hasDerivAt_frameDot hT hN).congr_of_eventuallyEq he
    have hp := h.unique (hasDerivAt_const s (0 : ℝ))
    rw [smul_dotProduct, hNN.self_of_nhds, smul_eq_mul, mul_one] at hp
    linarith
  have hv := expand_orthogonalFrenet hTT.self_of_nhds hNN.self_of_nhds hTN.self_of_nhds v
  rw [hNv, hTv, zero_smul, zero_add, neg_smul, ← sub_eq_add_neg] at hv
  have hN' : HasDerivAt N (τL • B s-u • T s) s := hN.congr_deriv hv
  refine ⟨hN', (hasDerivAt_frameCross hT hN').congr_deriv ?_⟩
  change (u • N s) ⨯₃ N s + T s ⨯₃ (τL • (T s ⨯₃ N s)-u • T s) = _
  have hFirst : (u • N s) ⨯₃ N s = 0 := by
    rw [map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  have hDouble : T s ⨯₃ (T s ⨯₃ N s) = -N s := by
    rw [cross_cross_eq_smul_sub_smul', hTN.self_of_nhds, hTT.self_of_nhds,
      zero_smul, one_smul, zero_sub]
  rw [hFirst, zero_add, map_sub, map_smul, map_smul, cross_self, smul_zero, sub_zero, hDouble]
  simp only [smul_neg, neg_smul]

end

end GarrenBoozer.NearAxis
