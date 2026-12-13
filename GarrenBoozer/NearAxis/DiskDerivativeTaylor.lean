import GarrenBoozer.NearAxis.DiskTaylor
import GarrenBoozer.Geometry.MHD
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-! The derivative of a genuine finite transverse Taylor polynomial through
linear output order. The higher-order analogue is a separate interface. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial
open scoped BigOperators

noncomputable section

def transverseBasis (i : Fin 2) : Transverse := Pi.single i 1

private theorem transverse_basis_expansion (p : Transverse) :
    p = p 0 • transverseBasis 0 + p 1 • transverseBasis 1 := by
  ext j
  fin_cases j <;> simp [transverseBasis]

noncomputable def transversePartial (f : Transverse → ℝ) (i : Fin 2) (a : Transverse) : ℝ :=
  fderiv ℝ f a (transverseBasis i)

private theorem partial_fderiv {f : Transverse → ℝ} (hf : ContDiffAt ℝ 2 f 0) (i : Fin 2)
    (w : Transverse) :
    fderiv ℝ (transversePartial f i) 0 w = fderiv ℝ (fderiv ℝ f) 0 w (transverseBasis i) := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  unfold transversePartial
  rw [fderiv_clm_apply h (differentiableAt_const (transverseBasis i))]
  simp

private theorem eval_diskTaylor_one (f : Transverse → ℝ) (w : Transverse) :
    eval w (diskTaylor f 1) = f 0 + fderiv ℝ f 0 w := by
  simp [diskTaylor, Finset.sum_range_succ, eval_multilinearDiagonalPolynomial]

private theorem eval_diskTaylor_two (f : Transverse → ℝ) (w : Transverse) :
    eval w (diskTaylor f 2) = f 0 + fderiv ℝ f 0 w +
      (fderiv ℝ (fderiv ℝ f) 0 w w) / 2 := by
  norm_num [diskTaylor, Finset.sum_range_succ, eval_multilinearDiagonalPolynomial,
    iteratedFDeriv_two_apply, div_eq_mul_inv]
  ring

private theorem eval_diskTaylor_one_coordinates (f : Transverse → ℝ) :
    diskTaylor f 1 = C (f 0) + C (transversePartial f 0 0) * X 0 + C (transversePartial f 1 0) * X 1 := by
  apply MvPolynomial.funext
  intro w
  rw [eval_diskTaylor_one]
  have h : fderiv ℝ f 0 w = w 0 * transversePartial f 0 0 + w 1 * transversePartial f 1 0 := by
    nth_rw 1 [transverse_basis_expansion w]
    simp [transversePartial]
  rw [h]
  simp only [map_add, map_mul, eval_C, eval_X]
  ring

private theorem diskTaylor_two_coordinates {f : Transverse → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    let H := fderiv ℝ (fderiv ℝ f) 0
    let U := transverseBasis 0
    let V := transverseBasis 1
    diskTaylor f 2 = diskTaylor f 1 + C (H U U / 2) * (X 0) ^ 2 +
      C (H U V) * X 0 * X 1 + C (H V V / 2) * (X 1) ^ 2 := by
  intro H U V
  apply MvPolynomial.funext
  intro w
  rw [eval_diskTaylor_two]
  simp only [map_add, map_mul, map_pow, eval_C, eval_X, eval_diskTaylor_one]
  have hw : w = w 0 • U + w 1 • V := transverse_basis_expansion w
  have hx : H w = w 0 • H U + w 1 • H V := by
    nth_rw 1 [hw]
    simp
  have hy (z : Transverse) : H z w = w 0 * H z U + w 1 * H z V := by
    nth_rw 1 [hw]
    simp
  have hsym : H V U = H U V := (hf.isSymmSndFDerivAt (by simp)).eq V U
  rw [show fderiv ℝ (fderiv ℝ f) 0 w w = H w w from rfl, hx]
  simp only [add_apply, smul_apply, smul_eq_mul, hy, hsym]
  ring

/-- For a real `C²` scalar offset the Taylor polynomial of its transverse
partial through degree one is the partial of its degree-two Taylor polynomial. -/
theorem diskTaylor_transversePartial_one {f : Transverse → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (i : Fin 2) : diskTaylor (transversePartial f i) 1 = pderiv i (diskTaylor f 2) := by
  let H := fderiv ℝ (fderiv ℝ f) 0
  have hHalf : (C (1 / 2 : ℝ) : DiskPolynomial ℝ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  have hTwo (z : ℝ) (p : DiskPolynomial ℝ) : p * C (z * (1 / 2)) * 2 = p * C z := by
    rw [map_mul, ← mul_assoc p, mul_assoc (p * C z), hHalf, mul_one]
  have hsym : H (transverseBasis 1) (transverseBasis 0) = H (transverseBasis 0) (transverseBasis 1) :=
    (hf.isSymmSndFDerivAt (by simp)).eq _ _
  rw [diskTaylor_two_coordinates hf, eval_diskTaylor_one_coordinates (transversePartial f i),
    eval_diskTaylor_one_coordinates f]
  fin_cases i <;>
    simp [transversePartial, partial_fderiv hf, pderiv_X, hsym, H]
  all_goals
    ring_nf
    rw [hTwo]
    ring

def transverseInclusion : Transverse →L[ℝ] Geometry.Vec3 ℝ :=
  let Pu : Transverse →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let Pv : Transverse →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  ContinuousLinearMap.pi ![Pu, Pv, 0]

def transverseSlice (φ : ℝ) (w : Transverse) : Geometry.Vec3 ℝ :=
  transverseInclusion w + φ • Geometry.basisPhi

theorem transverseSlice_coordinates (φ : ℝ) (w : Transverse) :
    transverseSlice φ w = ![w 0, w 1, φ] := by
  ext j
  fin_cases j <;> simp [transverseSlice, transverseInclusion, Geometry.basisPhi]

theorem transverseInclusion_basis (i : Fin 2) :
    transverseInclusion (transverseBasis i) = Pi.single i.castSucc (1 : ℝ) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [transverseInclusion, transverseBasis, Pi.single_apply]

/-- Restricting an actual chart scalar to a meridional slice preserves the
ordinary ambient transverse partial derivatives at an arbitrary differentiable point. -/
theorem transversePartial_slice {f : Geometry.Vec3 ℝ → ℝ} {φ : ℝ} {w : Transverse}
    (hF : DifferentiableAt ℝ f (transverseSlice φ w)) (i : Fin 2) :
    transversePartial (f ∘ transverseSlice φ) i w =
      fderiv ℝ f (transverseSlice φ w) (Pi.single i.castSucc (1 : ℝ)) := by
  have hSlice : HasFDerivAt (transverseSlice φ) transverseInclusion w :=
    transverseInclusion.hasFDerivAt.add_const _
  unfold transversePartial
  rw [(hF.hasFDerivAt.comp w hSlice).fderiv, ContinuousLinearMap.comp_apply,
    transverseInclusion_basis]

end

end GarrenBoozer.NearAxis
