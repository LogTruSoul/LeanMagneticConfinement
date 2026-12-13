import GarrenBoozer.Geometry.Frenet
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Curvature and torsion variations at the unit circle. The components are
ordered outward radial, azimuthal, vertical, at the selected point on it. -/

namespace GarrenBoozer.Geometry

open Matrix

private theorem hasDerivAt_dot {f g : ℝ → Vec3 ℝ} {f' g' : Vec3 ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun δ ↦ f δ ⬝ᵥ g δ) (f' ⬝ᵥ g s + f s ⬝ᵥ g') s := by
  have hd (j : Fin 3) := (hasDerivAt_pi.mp hf j).mul (hasDerivAt_pi.mp hg j)
  have h := HasDerivAt.add (HasDerivAt.add (hd 0) (hd 1)) (hd 2)
  simp only [dotProduct, Fin.sum_univ_three]
  apply h.congr_deriv
  ring

private theorem hasDerivAt_cross {f g : ℝ → Vec3 ℝ} {f' g' : Vec3 ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun δ ↦ f δ ⨯₃ g δ) (f' ⨯₃ g s + f s ⨯₃ g') s := by
  rw [hasDerivAt_pi]
  intro i
  have hd (j k : Fin 3) := (hasDerivAt_pi.mp hf j).mul (hasDerivAt_pi.mp hg k)
  fin_cases i
  · exact ((hd 1 2).sub (hd 2 1)).congr_deriv (by simp [cross_apply]; ring)
  · exact ((hd 2 0).sub (hd 0 2)).congr_deriv (by simp [cross_apply]; ring)
  · exact ((hd 0 1).sub (hd 1 0)).congr_deriv (by simp [cross_apply]; ring)

noncomputable def curvatureOfDerivatives (V A : Vec3 ℝ) : ℝ :=
  Real.sqrt ((V ⨯₃ A) ⬝ᵥ (V ⨯₃ A)) / (Real.sqrt (V ⬝ᵥ V)) ^ 3

noncomputable def torsionOfDerivatives (V A J : Vec3 ℝ) : ℝ :=
  ((V ⨯₃ A) ⬝ᵥ J) / ((V ⨯₃ A) ⬝ᵥ (V ⨯₃ A))

theorem curvatureVariation_at_circle {V A : ℝ → Vec3 ℝ} {V₁ A₁ : Vec3 ℝ}
    (hV : HasDerivAt V V₁ 0) (hA : HasDerivAt A A₁ 0)
    (hV₀ : V 0 = basisV) (hA₀ : A 0 = -basisU) :
    HasDerivAt (fun δ ↦ curvatureOfDerivatives (V δ) (A δ)) (-A₁ 0 - 2 * V₁ 1) 0 := by
  let cross : ℝ → Vec3 ℝ := fun δ ↦ V δ ⨯₃ A δ
  have hcross : HasDerivAt cross (V₁ ⨯₃ A 0 + V 0 ⨯₃ A₁) 0 := hasDerivAt_cross hV hA
  have hcrossNorm : cross 0 ⬝ᵥ cross 0 = 1 := by
    simp [cross, hV₀, hA₀, cross_apply, dotProduct, basisU, basisV, Fin.sum_univ_three]
  have hspeed : V 0 ⬝ᵥ V 0 = 1 := by
    simp [hV₀, dotProduct, basisV, Fin.sum_univ_three]
  have h1 := (hasDerivAt_dot hcross hcross).sqrt (by rw [hcrossNorm]; norm_num)
  have h2 := ((hasDerivAt_dot hV hV).sqrt (by rw [hspeed]; norm_num)).pow 3
  have h := h1.div h2 (by simp [Pi.pow_apply, hspeed])
  unfold curvatureOfDerivatives
  apply h.congr_deriv
  simp [cross, hV₀, hA₀, cross_apply, dotProduct, basisU, basisV, Fin.sum_univ_three]
  ring

theorem torsionVariation_at_circle {V A J : ℝ → Vec3 ℝ} {V₁ A₁ J₁ : Vec3 ℝ}
    (hV : HasDerivAt V V₁ 0) (hA : HasDerivAt A A₁ 0) (hJ : HasDerivAt J J₁ 0)
    (hV₀ : V 0 = basisV) (hA₀ : A 0 = -basisU) (hJ₀ : J 0 = -basisV) :
    HasDerivAt (fun δ ↦ torsionOfDerivatives (V δ) (A δ) (J δ)) (J₁ 2 + V₁ 2) 0 := by
  let cross : ℝ → Vec3 ℝ := fun δ ↦ V δ ⨯₃ A δ
  have hcross : HasDerivAt cross (V₁ ⨯₃ A 0 + V 0 ⨯₃ A₁) 0 := hasDerivAt_cross hV hA
  have hcrossNorm : cross 0 ⬝ᵥ cross 0 = 1 := by
    simp [cross, hV₀, hA₀, cross_apply, dotProduct, basisU, basisV, Fin.sum_univ_three]
  have h := (hasDerivAt_dot hcross hJ).div (hasDerivAt_dot hcross hcross) (by rw [hcrossNorm]; norm_num)
  unfold torsionOfDerivatives
  apply h.congr_deriv
  simp [cross, hV₀, hA₀, hJ₀, cross_apply, dotProduct, basisU, basisV, Fin.sum_univ_three, add_comm]

noncomputable def circleRadial (φ : ℝ) : Vec3 ℝ := ![Real.cos φ, Real.sin φ, 0]
noncomputable def circleTangent (φ : ℝ) : Vec3 ℝ := ![-Real.sin φ, Real.cos φ, 0]

theorem hasDerivAt_circleRadial (φ : ℝ) : HasDerivAt circleRadial (circleTangent φ) φ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos φ
  · exact Real.hasDerivAt_sin φ
  · exact hasDerivAt_const φ 0

theorem hasDerivAt_circleTangent (φ : ℝ) : HasDerivAt circleTangent (-circleRadial φ) φ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_sin φ).neg
  · exact Real.hasDerivAt_cos φ
  · simpa [circleTangent, circleRadial] using hasDerivAt_const φ (0 : ℝ)

/-- A general circular-axis displacement, including its tangential component. -/
noncomputable def cylindricalVector (F H G : ℝ → ℝ) (φ : ℝ) : Vec3 ℝ :=
  F φ • circleRadial φ + H φ • circleTangent φ + G φ • basisPhi

theorem hasDerivAt_cylindricalVector {F H G : ℝ → ℝ} {φ F' H' G' : ℝ}
    (hF : HasDerivAt F F' φ) (hH : HasDerivAt H H' φ) (hG : HasDerivAt G G' φ) :
    HasDerivAt (cylindricalVector F H G)
      ((F' - H φ) • circleRadial φ + (H' + F φ) • circleTangent φ + G' • basisPhi) φ := by
  have hR := hF.smul (hasDerivAt_circleRadial φ)
  have hT := hH.smul (hasDerivAt_circleTangent φ)
  have hZ := hG.smul_const (basisPhi : Vec3 ℝ)
  have h := HasDerivAt.add (HasDerivAt.add hR hT) hZ
  apply h.congr_deriv
  ext i
  simp [smul_eq_mul]
  ring

noncomputable def displacedCircle (η : ℝ → Vec3 ℝ) (δ φ : ℝ) : Vec3 ℝ :=
  circleRadial φ + δ • η φ

private theorem circleRadial_contDiff (n : ℕ) : ContDiff ℝ n circleRadial := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

private theorem circleRadial_iteratedDeriv_one : iteratedDeriv 1 circleRadial = circleTangent := by
  ext s i
  rw [iteratedDeriv_one, (hasDerivAt_circleRadial s).deriv]

private theorem circleRadial_deriv : deriv circleRadial = circleTangent :=
  funext (fun s ↦ (hasDerivAt_circleRadial s).deriv)

private theorem circleRadial_iteratedDeriv_two : iteratedDeriv 2 circleRadial = -circleRadial := by
  ext s i
  change iteratedDeriv (1 + 1) circleRadial s i = _
  rw [iteratedDeriv_succ']
  rw [circleRadial_deriv]
  rw [iteratedDeriv_one, (hasDerivAt_circleTangent s).deriv]
  rfl

private theorem circleRadial_iteratedDeriv_three : iteratedDeriv 3 circleRadial = -circleTangent := by
  ext s i
  change iteratedDeriv (2 + 1) circleRadial s i = _
  rw [iteratedDeriv_succ']
  rw [circleRadial_deriv]
  change iteratedDeriv (1 + 1) circleTangent s i = _
  rw [iteratedDeriv_succ']
  rw [show deriv circleTangent = -circleRadial by
    funext t; exact (hasDerivAt_circleTangent t).deriv]
  simp [circleRadial_deriv]

private theorem iteratedDeriv_displacedCircle {η : ℝ → Vec3 ℝ} {k : ℕ}
    (hη : ContDiffAt ℝ k η 0) (δ : ℝ) :
    iteratedDeriv k (displacedCircle η δ) 0 =
      iteratedDeriv k circleRadial 0 + δ • iteratedDeriv k η 0 := by
  unfold displacedCircle
  rw [iteratedDeriv_fun_add (circleRadial_contDiff k).contDiffAt (hη.const_smul δ)]
  simp

private theorem hasDerivAt_displacedCircle_iteratedDeriv {η : ℝ → Vec3 ℝ} {k : ℕ}
    (hη : ContDiffAt ℝ k η 0) :
    HasDerivAt (fun δ ↦ iteratedDeriv k (displacedCircle η δ) 0) (iteratedDeriv k η 0) 0 := by
  simp_rw [iteratedDeriv_displacedCircle hη]
  have h := HasDerivAt.add (hasDerivAt_const 0 (iteratedDeriv k circleRadial 0))
    ((hasDerivAt_id (0 : ℝ)).smul_const (iteratedDeriv k η 0))
  exact h.congr_deriv (by simp)

/-- Curvature variation of the affine family of circular-axis displacements,
at the base point with azimuth zero. `η` needs only two azimuthal derivatives. -/
theorem curvatureVariation_displacedCircle {η : ℝ → Vec3 ℝ} (hη : ContDiffAt ℝ 2 η 0) :
    HasDerivAt (fun δ ↦ curvatureOfDerivatives (iteratedDeriv 1 (displacedCircle η δ) 0)
      (iteratedDeriv 2 (displacedCircle η δ) 0))
      (-iteratedDeriv 2 η 0 0 - 2 * iteratedDeriv 1 η 0 1) 0 := by
  have hη₁ : ContDiffAt ℝ 1 η 0 := hη.of_le (by norm_num)
  apply curvatureVariation_at_circle (hasDerivAt_displacedCircle_iteratedDeriv hη₁)
    (hasDerivAt_displacedCircle_iteratedDeriv hη)
  · rw [iteratedDeriv_displacedCircle hη₁, circleRadial_iteratedDeriv_one]
    simp [circleTangent, basisV]
  · rw [iteratedDeriv_displacedCircle hη, circleRadial_iteratedDeriv_two]
    simp [circleRadial, basisU]

theorem torsionVariation_displacedCircle {η : ℝ → Vec3 ℝ} (hη : ContDiffAt ℝ 3 η 0) :
    HasDerivAt (fun δ ↦ torsionOfDerivatives (iteratedDeriv 1 (displacedCircle η δ) 0)
      (iteratedDeriv 2 (displacedCircle η δ) 0) (iteratedDeriv 3 (displacedCircle η δ) 0))
      (iteratedDeriv 3 η 0 2 + iteratedDeriv 1 η 0 2) 0 := by
  have hη₁ : ContDiffAt ℝ 1 η 0 := hη.of_le (by norm_num)
  have hη₂ : ContDiffAt ℝ 2 η 0 := hη.of_le (by norm_num)
  apply torsionVariation_at_circle (hasDerivAt_displacedCircle_iteratedDeriv hη₁)
    (hasDerivAt_displacedCircle_iteratedDeriv hη₂) (hasDerivAt_displacedCircle_iteratedDeriv hη)
  · rw [iteratedDeriv_displacedCircle hη₁, circleRadial_iteratedDeriv_one]
    simp [circleTangent, basisV]
  · rw [iteratedDeriv_displacedCircle hη₂, circleRadial_iteratedDeriv_two]
    simp [circleRadial, basisU]
  · rw [iteratedDeriv_displacedCircle hη, circleRadial_iteratedDeriv_three]
    simp [circleTangent, basisV]

private theorem cylindricalVector_contDiffAt {F H G : ℝ → ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ n F 0) (hH : ContDiffAt ℝ n H 0) (hG : ContDiffAt ℝ n G 0) :
    ContDiffAt ℝ n (cylindricalVector F H G) 0 := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · simpa [cylindricalVector, circleRadial, circleTangent, basisPhi, sub_eq_add_neg] using
      (hF.mul Real.contDiff_cos.contDiffAt).sub (hH.mul Real.contDiff_sin.contDiffAt)
  · simpa [cylindricalVector, circleRadial, circleTangent, basisPhi] using
      (hF.mul Real.contDiff_sin.contDiffAt).add (hH.mul Real.contDiff_cos.contDiffAt)
  · simpa [cylindricalVector, circleRadial, circleTangent, basisPhi] using hG

private theorem iteratedDeriv_component {η : ℝ → Vec3 ℝ} {n : ℕ} (hη : ContDiffAt ℝ n η 0)
    (i : Fin 3) : iteratedDeriv n η 0 i = iteratedDeriv n (fun s ↦ η s i) 0 := by
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have h := P.iteratedFDeriv_comp_left hη (le_rfl : (n : WithTop ℕ∞) ≤ n)
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  change P (iteratedFDeriv ℝ n η 0 (fun _ ↦ 1)) = iteratedFDeriv ℝ n (P ∘ η) 0 (fun _ ↦ 1)
  rw [h]
  rfl

/-- For a circular-axis displacement, the first curvature variation is
`−F″−F`. In particular the tangential displacement cancels. -/
theorem curvatureVariation_cylindrical {F H G : ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F 0) (hH : ContDiffAt ℝ 2 H 0) (hG : ContDiffAt ℝ 2 G 0) :
    let η := cylindricalVector F H G
    HasDerivAt (fun δ ↦ curvatureOfDerivatives (iteratedDeriv 1 (displacedCircle η δ) 0)
      (iteratedDeriv 2 (displacedCircle η δ) 0)) (-iteratedDeriv 2 F 0 - F 0) 0 := by
  intro η
  have hη := cylindricalVector_contDiffAt hF hH hG
  apply (curvatureVariation_displacedCircle hη).congr_deriv
  have h₁ : ContDiffAt ℝ 1 η 0 := hη.of_le (by norm_num)
  rw [iteratedDeriv_component hη 0, iteratedDeriv_component h₁ 1]
  have hFunctionU : (fun s ↦ η s 0) = fun s ↦ F s * Real.cos s - H s * Real.sin s := by
    funext s
    simp [η, cylindricalVector, circleRadial, circleTangent, basisPhi, sub_eq_add_neg]
  have hFunctionV : (fun s ↦ η s 1) = fun s ↦ F s * Real.sin s + H s * Real.cos s := by
    funext s
    simp [η, cylindricalVector, circleRadial, circleTangent, basisPhi]
  rw [hFunctionU, hFunctionV,
    iteratedDeriv_fun_sub (hF.mul Real.contDiff_cos.contDiffAt) (hH.mul Real.contDiff_sin.contDiffAt),
    iteratedDeriv_fun_mul hF Real.contDiff_cos.contDiffAt, iteratedDeriv_fun_mul hH Real.contDiff_sin.contDiffAt,
    iteratedDeriv_fun_add ((hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mul Real.contDiff_sin.contDiffAt)
      ((hH.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mul Real.contDiff_cos.contDiffAt),
    iteratedDeriv_fun_mul (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) Real.contDiff_sin.contDiffAt,
    iteratedDeriv_fun_mul (hH.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) Real.contDiff_cos.contDiffAt]
  have hcos₂ : iteratedDeriv 2 Real.cos 0 = -1 := by
    change iteratedDeriv (1 + 1) Real.cos 0 = _
    simp [iteratedDeriv_succ', Real.deriv_sin]
  have hsin₂ : iteratedDeriv 2 Real.sin 0 = 0 := by
    change iteratedDeriv (1 + 1) Real.sin 0 = _
    simp [iteratedDeriv_succ', Real.deriv_sin]
  norm_num [Finset.sum_range_succ, hcos₂, hsin₂, Real.deriv_sin, Real.deriv_cos]
  ring

theorem torsionVariation_cylindrical {F H G : ℝ → ℝ}
    (hF : ContDiffAt ℝ 3 F 0) (hH : ContDiffAt ℝ 3 H 0) (hG : ContDiffAt ℝ 3 G 0) :
    let η := cylindricalVector F H G
    HasDerivAt (fun δ ↦ torsionOfDerivatives (iteratedDeriv 1 (displacedCircle η δ) 0)
      (iteratedDeriv 2 (displacedCircle η δ) 0) (iteratedDeriv 3 (displacedCircle η δ) 0))
      (iteratedDeriv 3 G 0 + iteratedDeriv 1 G 0) 0 := by
  intro η
  have hη := cylindricalVector_contDiffAt hF hH hG
  apply (torsionVariation_displacedCircle hη).congr_deriv
  have h₁ : ContDiffAt ℝ 1 η 0 := hη.of_le (by norm_num)
  rw [iteratedDeriv_component hη 2, iteratedDeriv_component h₁ 2]
  have hFunction : (fun s ↦ η s 2) = G := by
    funext s
    simp [η, cylindricalVector, circleRadial, circleTangent, basisPhi]
  rw [hFunction]

end GarrenBoozer.Geometry
