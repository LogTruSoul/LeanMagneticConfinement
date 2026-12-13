import GarrenBoozer.Geometry.DiskPullback
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The magnetic differential equation from the physical MHD force law, as a
local identity away from the polar-coordinate singularity. -/

namespace GarrenBoozer.Geometry

open Matrix Filter
open scoped Topology

/-- Evaluate `I(ψ) dθ + G(ψ) dφ + β dψ` on a coordinate vector. The angular
functions in this formula are local lifts about a point away from the axis. -/
noncomputable def boozerOneForm (ψ θ φ β : Vec3 ℝ → ℝ) (I G : ℝ → ℝ)
    (a x : Vec3 ℝ) : ℝ :=
  I (ψ a) * fderiv ℝ θ a x + G (ψ a) * fderiv ℝ φ a x + β a * fderiv ℝ ψ a x

private theorem fderiv_scalarDifferential {f g : Vec3 ℝ → ℝ} {a : Vec3 ℝ}
    (hf : DifferentiableAt ℝ f a) (hg' : DifferentiableAt ℝ (fderiv ℝ g) a)
    (x y : Vec3 ℝ) :
    fderiv ℝ (fun t ↦ f t * fderiv ℝ g t y) a x =
      fderiv ℝ f a x * fderiv ℝ g a y + f a * fderiv ℝ (fderiv ℝ g) a x y := by
  have hy := differentiableAt_const y (𝕜 := ℝ) (x := a)
  rw [fderiv_fun_mul hf (hg'.clm_apply hy), fderiv_clm_apply hg' hy]
  simp [mul_comm, add_comm]

private theorem fderiv_profile {ψ : Vec3 ℝ → ℝ} {F : ℝ → ℝ} {a : Vec3 ℝ}
    (hψ : DifferentiableAt ℝ ψ a) (hF : DifferentiableAt ℝ F (ψ a)) (x : Vec3 ℝ) :
    fderiv ℝ (F ∘ ψ) a x = deriv F (ψ a) * fderiv ℝ ψ a x := by
  rw [fderiv_comp a hF hψ, ← toSpanSingleton_deriv]
  simp [mul_comm]

theorem alternatingDerivative_boozerOneForm {ψ θ φ β : Vec3 ℝ → ℝ} {I G : ℝ → ℝ}
    {a : Vec3 ℝ} (hψ : ContDiffAt ℝ 2 ψ a) (hθ : ContDiffAt ℝ 2 θ a)
    (hφ : ContDiffAt ℝ 2 φ a) (hβ : DifferentiableAt ℝ β a)
    (hI : DifferentiableAt ℝ I (ψ a)) (hG : DifferentiableAt ℝ G (ψ a))
    (x y : Vec3 ℝ) :
    alternatingDerivative (boozerOneForm ψ θ φ β I G) a x y =
      deriv I (ψ a) * (fderiv ℝ ψ a x * fderiv ℝ θ a y - fderiv ℝ ψ a y * fderiv ℝ θ a x) +
      deriv G (ψ a) * (fderiv ℝ ψ a x * fderiv ℝ φ a y - fderiv ℝ ψ a y * fderiv ℝ φ a x) +
      ((fderiv ℝ β a) x * fderiv ℝ ψ a y - (fderiv ℝ β a) y * fderiv ℝ ψ a x) := by
  have hFderiv {f : Vec3 ℝ → ℝ} (h : ContDiffAt ℝ 2 f a) :
      DifferentiableAt ℝ (fderiv ℝ f) a :=
    (h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hψ₁ := hψ.differentiableAt (by norm_num)
  have hfI := hI.comp a hψ₁
  have hfG := hG.comp a hψ₁
  have heval {f : Vec3 ℝ → ℝ} (h : DifferentiableAt ℝ (fderiv ℝ f) a) (v : Vec3 ℝ) :
      DifferentiableAt ℝ (fun t ↦ fderiv ℝ f t v) a := h.clm_apply (differentiableAt_const v)
  have hθ' := hFderiv hθ
  have hφ' := hFderiv hφ
  have hψ' := hFderiv hψ
  have htermI (v : Vec3 ℝ) : DifferentiableAt ℝ (fun t ↦ (I ∘ ψ) t * fderiv ℝ θ t v) a :=
    hfI.mul (heval hθ' v)
  have htermG (v : Vec3 ℝ) : DifferentiableAt ℝ (fun t ↦ (G ∘ ψ) t * fderiv ℝ φ t v) a :=
    hfG.mul (heval hφ' v)
  have htermβ (v : Vec3 ℝ) : DifferentiableAt ℝ (fun t ↦ β t * fderiv ℝ ψ t v) a :=
    hβ.mul (heval hψ' v)
  have hd (v w : Vec3 ℝ) : fderiv ℝ (boozerOneForm ψ θ φ β I G · v) a w =
      (fderiv ℝ (I ∘ ψ) a w * fderiv ℝ θ a v + (I ∘ ψ) a * fderiv ℝ (fderiv ℝ θ) a w v) +
      (fderiv ℝ (G ∘ ψ) a w * fderiv ℝ φ a v + (G ∘ ψ) a * fderiv ℝ (fderiv ℝ φ) a w v) +
      (fderiv ℝ β a w * fderiv ℝ ψ a v + β a * fderiv ℝ (fderiv ℝ ψ) a w v) := by
    change fderiv ℝ (fun t ↦ (I ∘ ψ) t * fderiv ℝ θ t v +
      (G ∘ ψ) t * fderiv ℝ φ t v + β t * fderiv ℝ ψ t v) a w = _
    rw [fderiv_fun_add ((htermI v).fun_add (htermG v)) (htermβ v),
      fderiv_fun_add (htermI v) (htermG v)]
    simp only [add_apply]
    rw [fderiv_scalarDifferential hfI hθ', fderiv_scalarDifferential hfG hφ',
      fderiv_scalarDifferential hβ hψ']
  rw [alternatingDerivative, hd y x, hd x y,
    (hθ.isSymmSndFDerivAt (by simp)).eq x y,
    (hφ.isSymmSndFDerivAt (by simp)).eq x y,
    (hψ.isSymmSndFDerivAt (by simp)).eq x y]
  simp only [fderiv_profile hψ₁ hI, fderiv_profile hψ₁ hG]
  ring

/-- Off-axis identity for the fifth residual in Eq. (7), using a `C²` chart and
local lifts of the Boozer coordinates. The Boozer one-form and pressure are
assumed on a neighborhood, because their first derivatives enter force balance. -/
theorem magneticDifferentialEquation_of_mhd {B chart : Vec3 ℝ → Vec3 ℝ}
    {p ψ θ φ β : Vec3 ℝ → ℝ} {I G P : ℝ → ℝ} {a : Vec3 ℝ} {c : DiskCoordinates ℝ}
    (hmhd : MagnetohydrostaticAt B p (chart a)) (hB : DifferentiableAt ℝ B (chart a))
    (hp : DifferentiableAt ℝ p (chart a)) (hChart : ContDiffAt ℝ 2 chart a)
    (hψ : ContDiffAt ℝ 2 ψ a) (hθ : ContDiffAt ℝ 2 θ a) (hφ : ContDiffAt ℝ 2 φ a)
    (hβ : DifferentiableAt ℝ β a) (hI : DifferentiableAt ℝ I (ψ a))
    (hG : DifferentiableAt ℝ G (ψ a)) (hP : DifferentiableAt ℝ P (ψ a))
    (hq : c.q ≠ 0) (hB₀ : c.B₀ ≠ 0) (hT : c.T ≠ 0)
    (hcontra : fderiv ℝ chart a c.direction = c.T • B (chart a))
    (hcov : pullbackDual B chart =ᶠ[𝓝 a] boozerOneForm ψ θ φ β I G)
    (hpressure : p ∘ chart =ᶠ[𝓝 a] P ∘ ψ)
    (hψcoord : ∀ y, fderiv ℝ ψ a y = c.dpsi y)
    (hθcoord : ∀ y, fderiv ℝ θ a y = c.dtheta y)
    (hφcoord : ∀ y, fderiv ℝ φ a y = y 2) :
    fderiv ℝ β a c.direction - deriv G (ψ a) - c.iota * deriv I (ψ a) -
      deriv P (ψ a) * c.T = 0 := by
  apply c.magneticDifferentialEquation hq hB₀ hT (deriv I (ψ a)) (deriv G (ψ a))
    (deriv P (ψ a)) (fderiv ℝ β a).toLinearMap
  intro y
  have hx : fderiv ℝ chart a (c.T⁻¹ • c.direction) = B (chart a) := by
    rw [map_smul, hcontra, smul_smul, inv_mul_cancel₀ hT, one_smul]
  have h := forceBalance_pullback hmhd hB hp hChart hx y
  have heq (v : Vec3 ℝ) : (pullbackDual B chart · v) =ᶠ[𝓝 a] (boozerOneForm ψ θ φ β I G · v) :=
    hcov.mono fun _ h ↦ congrFun h v
  have hform : alternatingDerivative (pullbackDual B chart) a (c.T⁻¹ • c.direction) y =
      alternatingDerivative (boozerOneForm ψ θ φ β I G) a (c.T⁻¹ • c.direction) y := by
    rw [alternatingDerivative, alternatingDerivative, (heq y).fderiv_eq,
      (heq (c.T⁻¹ • c.direction)).fderiv_eq]
  rw [hform, alternatingDerivative_boozerOneForm hψ hθ hφ hβ hI hG,
    hpressure.fderiv_eq, fderiv_profile (hψ.differentiableAt (by norm_num)) hP] at h
  simpa only [DiskCoordinates.exterior, ContinuousLinearMap.coe_coe,
    hψcoord, hθcoord, hφcoord] using h

end GarrenBoozer.Geometry
