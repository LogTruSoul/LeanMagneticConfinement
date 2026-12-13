import GarrenBoozer.Geometry.BoozerDisk
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Finite-regularity pullback of the Euclidean force law by a local disk chart. -/

namespace GarrenBoozer.Geometry

open Matrix

/-- Exterior differentiation in Euclidean coordinates, evaluated on constant vectors. -/
noncomputable def alternatingDerivative (ω : Vec3 ℝ → Vec3 ℝ → ℝ) (a x y : Vec3 ℝ) : ℝ :=
  fderiv ℝ (ω · y) a x - fderiv ℝ (ω · x) a y

noncomputable def pullbackDual (B chart : Vec3 ℝ → Vec3 ℝ) (a x : Vec3 ℝ) : ℝ :=
  B (chart a) ⬝ᵥ fderiv ℝ chart a x

private theorem fderiv_dotProduct {f g : Vec3 ℝ → Vec3 ℝ} {a : Vec3 ℝ}
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a) (x : Vec3 ℝ) :
    fderiv ℝ (fun b ↦ f b ⬝ᵥ g b) a x =
      fderiv ℝ f a x ⬝ᵥ g a + f a ⬝ᵥ fderiv ℝ g a x := by
  have fc (i : Fin 3) := ((ContinuousLinearMap.proj i).hasFDerivAt.comp a hf.hasFDerivAt)
  have gc (i : Fin 3) := ((ContinuousLinearMap.proj i).hasFDerivAt.comp a hg.hasFDerivAt)
  have hd (i : Fin 3) := (fc i).mul (gc i)
  have h := (((hd 0).add (hd 1)).add (hd 2)).fderiv
  simp only [dotProduct, Fin.sum_univ_three]
  erw [h]
  simp
  ring

/-- The derivative of the chart frame contributes a symmetric term, so it
cancels in the exterior derivative. This uses only two chart derivatives. -/
theorem alternatingDerivative_pullbackDual {B chart : Vec3 ℝ → Vec3 ℝ} {a : Vec3 ℝ}
    (hB : DifferentiableAt ℝ B (chart a)) (hChart : ContDiffAt ℝ 2 chart a) (x y : Vec3 ℝ) :
    alternatingDerivative (pullbackDual B chart) a x y =
      exteriorOf (fderiv ℝ B (chart a)).toLinearMap
        (fderiv ℝ chart a x) (fderiv ℝ chart a y) := by
  have hC := hChart.differentiableAt (by norm_num)
  have hC' : DifferentiableAt ℝ (fderiv ℝ chart) a :=
    (hChart.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hsym := (hChart.isSymmSndFDerivAt (by simp)).eq x y
  have hApp (v : Vec3 ℝ) : DifferentiableAt ℝ (fun t ↦ fderiv ℝ chart t v) a :=
    hC'.clm_apply (differentiableAt_const v)
  have hEval (v w : Vec3 ℝ) : fderiv ℝ (fun t ↦ fderiv ℝ chart t v) a w =
      fderiv ℝ (fderiv ℝ chart) a w v := by
    rw [fderiv_clm_apply hC' (differentiableAt_const v)]
    simp
  unfold alternatingDerivative pullbackDual exteriorOf
  change fderiv ℝ (fun t ↦ (B ∘ chart) t ⬝ᵥ fderiv ℝ chart t y) a x -
      fderiv ℝ (fun t ↦ (B ∘ chart) t ⬝ᵥ fderiv ℝ chart t x) a y = _
  rw [fderiv_dotProduct (hB.comp a hC) (hApp y),
    fderiv_dotProduct (hB.comp a hC) (hApp x), fderiv_comp a hB hC]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe, hEval]
  rw [hsym]
  ring

noncomputable def chartFrame (chart : Vec3 ℝ → Vec3 ℝ) (a : Vec3 ℝ) : TangentFrame ℝ :=
  ⟨fderiv ℝ chart a basisU, fderiv ℝ chart a basisV, fderiv ℝ chart a basisPhi⟩

theorem chartFrame_lift (chart : Vec3 ℝ → Vec3 ℝ) (a x : Vec3 ℝ) :
    (chartFrame chart a).lift x = fderiv ℝ chart a x := by
  calc
    _ = fderiv ℝ chart a (x 0 • basisU + x 1 • basisV + x 2 • basisPhi) := by
      simp [chartFrame, TangentFrame.lift]
    _ = _ := congrArg _ (basis_expansion x).symm

theorem forceBalance_pullback {B chart : Vec3 ℝ → Vec3 ℝ} {p : Vec3 ℝ → ℝ} {a : Vec3 ℝ}
    (hmhd : MagnetohydrostaticAt B p (chart a)) (hB : DifferentiableAt ℝ B (chart a))
    (hp : DifferentiableAt ℝ p (chart a)) (hChart : ContDiffAt ℝ 2 chart a)
    {x : Vec3 ℝ} (hcontra : fderiv ℝ chart a x = B (chart a)) (y : Vec3 ℝ) :
    alternatingDerivative (pullbackDual B chart) a x y = fderiv ℝ (p ∘ chart) a y := by
  rw [alternatingDerivative_pullbackDual hB hChart, hcontra, forceBalance_exterior hmhd,
    fderiv_comp a hp (hChart.differentiableAt (by norm_num))]
  rfl

end GarrenBoozer.Geometry
