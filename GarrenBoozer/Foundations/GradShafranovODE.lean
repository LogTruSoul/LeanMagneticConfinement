import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.ODE.ExistUnique

namespace GarrenBoozer

open Filter Metric Set
open scoped Topology ContDiff

noncomputable section

/-- Radial part of the Grad–Shafranov equation when the two flux derivatives
on the right hand side are affine. -/
def gradShafranovRadial (p₂ k : ℝ) (f : ℝ → ℝ) (R : ℝ) : ℝ :=
  iteratedDeriv 2 f R - deriv f R / R + (p₂ * R^2 + k) * f R

private def circularReferenceRhs (p₁ f₁ p₂ k : ℝ) (v : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let K := p₂ * v 0^2 + k
  ![1, v 2, v 2 / v 0 - K * v 1 - 2 * v 3 - p₁ * v 0^2 - f₁,
       v 4, v 4 / v 0 - K * v 3 - 12 * v 5,
       v 6, v 6 / v 0 - K * v 5]

private theorem circularReferenceRhs_regular {n : WithTop ℕ∞} (p₁ f₁ p₂ k : ℝ) (v : Fin 7 → ℝ)
    (h : v 0 ≠ 0) : ContDiffAt ℝ n (circularReferenceRhs p₁ f₁ p₂ k) v := by
  have hProj (i : Fin 7) : ContDiffAt ℝ n (fun w : Fin 7 → ℝ => w i) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) i).contDiff.contDiffAt
  have hp : ContDiffAt ℝ n (fun w : Fin 7 → ℝ => p₂ * w 0^2 + k) v :=
    (contDiffAt_const.mul ((hProj 0).pow 2)).add contDiffAt_const
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_const
  · exact hProj 2
  · exact (((((hProj 2).div (hProj 0) h).sub (hp.mul (hProj 1))).sub
      (contDiffAt_const.mul (hProj 3))).sub
      (contDiffAt_const.mul ((hProj 0).pow 2))).sub contDiffAt_const
  · exact hProj 4
  · exact (((hProj 4).div (hProj 0) h).sub (hp.mul (hProj 3))).sub
      (contDiffAt_const.mul (hProj 5))
  · exact hProj 6
  · exact ((hProj 6).div (hProj 0) h).sub (hp.mul (hProj 5))

private theorem coordinate_hasDerivAt {f : ℝ → Fin 7 → ℝ} {g : Fin 7 → ℝ} {x : ℝ}
    (h : HasDerivAt f g x) (i : Fin 7) : HasDerivAt (fun t => f t i) (g i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) i).hasFDerivAt.comp_hasDerivAt x h

/-- The three exact radial ODEs of the quartic-in-height Grad–Shafranov
ansatz have a solution on a common open radial interval. -/
theorem exactCircularReference_radial_exists
    (p₁ f₁ p₂ k a₂ ap₂ a₄ : ℝ) :
    ∃ f₀ f₂ f₄ : ℝ → ℝ,
      f₀ 1 = 0 ∧ deriv f₀ 1 = 0 ∧ f₂ 1 = a₂ ∧ deriv f₂ 1 = ap₂ ∧
      f₄ 1 = a₄ ∧ deriv f₄ 1 = 0 ∧
      ∀ᶠ R in 𝓝 (1 : ℝ),
        ContDiffAt ℝ ∞ f₀ R ∧ ContDiffAt ℝ ∞ f₂ R ∧ ContDiffAt ℝ ∞ f₄ R ∧
        gradShafranovRadial p₂ k f₀ R = -2 * f₂ R - p₁ * R^2 - f₁ ∧
        gradShafranovRadial p₂ k f₂ R = -12 * f₄ R ∧
        gradShafranovRadial p₂ k f₄ R = 0 := by
  let v : Fin 7 → ℝ := ![1, 0, 0, a₂, ap₂, a₄, 0]
  let rhs := circularReferenceRhs p₁ f₁ p₂ k
  obtain ⟨α, hα⟩ :=
    (circularReferenceRhs_regular (n := 1) p₁ f₁ p₂ k v
      (by simp [v])).exists_eventually_eq_hasDerivAt 1
  let f := α v
  have hmap : Tendsto (fun r : ℝ => (v, r)) (𝓝 1) (𝓝 v ×ˢ 𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.prodMk tendsto_id
  have h : ∀ᶠ R in 𝓝 (1 : ℝ), f 1 = v ∧ HasDerivAt f (rhs (f R)) R :=
    hmap.eventually hα
  have hInit := (h.self_of_nhds).1
  have hFirst := h.mono (fun r hr i => coordinate_hasDerivAt hr.2 i)
  have hR : (fun r => f r 0) =ᶠ[𝓝 (1 : ℝ)] id := by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hFirst
    have hD {r : ℝ} (hr : r ∈ ball (1 : ℝ) ε) : HasDerivAt (fun t => f t 0) 1 r :=
      hsub hr 0
    have hball : ∀ᶠ r in 𝓝 (1 : ℝ), r ∈ ball (1 : ℝ) ε := ball_mem_nhds _ hε
    refine hball.mono ?_
    exact isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun r hr => (hD hr).differentiableAt.differentiableWithinAt)
      differentiable_id.differentiableOn
      (fun r hr => (hD hr).deriv.trans (hasDerivAt_id r).deriv.symm)
      (mem_ball_self hε) (by simp [hInit, v])
  refine ⟨fun r => f r 1, fun r => f r 3, fun r => f r 5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hInit, v]
  · rw [((hFirst.self_of_nhds 1).deriv : _ = f 1 2)]
    simp [hInit, v, rhs, circularReferenceRhs]
  · simp [hInit, v]
  · rw [((hFirst.self_of_nhds 3).deriv : _ = f 1 4)]
    simp [hInit, v, rhs, circularReferenceRhs]
  · simp [hInit, v]
  · rw [((hFirst.self_of_nhds 5).deriv : _ = f 1 6)]
    simp [hInit, v, rhs, circularReferenceRhs]
  · have hn : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ i, deriv (fun x => f x i) =ᶠ[𝓝 r]
        (fun x => rhs (f x) i) :=
      hFirst.eventually_nhds.mono (fun r hr i => hr.mono (fun _ ht => (ht i).deriv))
    have hRpos : ∀ᶠ r : ℝ in 𝓝 1, 0 < r := Ioi_mem_nhds (by norm_num)
    filter_upwards [hn, hFirst, hR, hRpos, h.eventually_nhds]
      with R hnear hpoint hRadius hpos hLocal
    change f R 0 = R at hRadius
    have hSmooth : ContDiffAt ℝ ∞ f R := by
      apply contDiffAt_infty.mpr
      intro n
      induction n with
      | zero =>
        obtain ⟨u, hu, hD⟩ := eventually_iff_exists_mem.mp hLocal
        exact contDiffAt_zero.mpr ⟨u, hu, fun x hx => (hD x hx).2.continuousAt.continuousWithinAt⟩
      | succ n ih =>
        rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
        let S : (Fin 7 → ℝ) ≃L[ℝ] (ℝ →L[ℝ] (Fin 7 → ℝ)) :=
          ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := Fin 7 → ℝ)
        refine ⟨fun r => S (rhs (f r)), ?_, ?_⟩
        · have hDeriv : ∀ᶠ r in 𝓝 R, HasFDerivAt f (S (rhs (f r))) r := by
            filter_upwards [hLocal] with r hr
            change HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (rhs (f r))) r
            exact hr.2.hasFDerivAt
          exact eventually_iff_exists_mem.mp hDeriv
        · have hNonzero : f R 0 ≠ 0 := by rw [hRadius]; exact hpos.ne'
          exact S.contDiff.contDiffAt.comp R
            ((circularReferenceRhs_regular p₁ f₁ p₂ k (f R) hNonzero).comp R ih)
    have hProj (i : Fin 7) : ContDiffAt ℝ ∞ (fun r => f r i) R :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) i).contDiff.contDiffAt).comp R hSmooth
    refine ⟨hProj 1, hProj 3, hProj 5, ?_⟩
    have h₀ : iteratedDeriv 2 (fun x => f x 1) R = rhs (f R) 2 := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      exact (hnear 1).deriv_eq.trans (hpoint 2).deriv
    have h₂ : iteratedDeriv 2 (fun x => f x 3) R = rhs (f R) 4 := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      exact (hnear 3).deriv_eq.trans (hpoint 4).deriv
    have h₄ : iteratedDeriv 2 (fun x => f x 5) R = rhs (f R) 6 := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      exact (hnear 5).deriv_eq.trans (hpoint 6).deriv
    have hh₀ : deriv (fun x => f x 1) R = f R 2 := (hpoint 1).deriv
    have hh₂ : deriv (fun x => f x 3) R = f R 4 := (hpoint 3).deriv
    have hh₄ : deriv (fun x => f x 5) R = f R 6 := (hpoint 5).deriv
    simp only [gradShafranovRadial, h₀, h₂, h₄, hh₀, hh₂, hh₄, rhs, circularReferenceRhs]
    change (_ / f R 0 - (p₂ * f R 0^2 + k) * f R 1 - 2*f R 3 - p₁*f R 0^2 - f₁) -
        f R 2/R + (p₂ * R^2 + k) * f R 1 = -2*f R 3 - p₁*R^2 - f₁ ∧
      (_ / f R 0 - (p₂ * f R 0^2 + k) * f R 3 - 12*f R 5) -
        f R 4/R + (p₂ * R^2 + k) * f R 3 = -12*f R 5 ∧
      (_ / f R 0 - (p₂ * f R 0^2 + k) * f R 5) -
        f R 6/R + (p₂ * R^2 + k) * f R 5 = 0
    rw [hRadius]
    refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem heightSecondDeriv (a b c z : ℝ) :
    iteratedDeriv 2 (fun x => a+b*x^2+c*x^4) z = 2*b+12*c*z^2 := by
  have h : deriv (fun x => a+b*x^2+c*x^4) =
      fun x => b*(2*x)+c*(4*x^3) := by
    funext x
    have h2 : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa using hasDerivAt_pow 2 x
    have h4 : HasDerivAt (fun y : ℝ => y^4) (4*x^3) x := by
      simpa using hasDerivAt_pow 4 x
    have hd := (((hasDerivAt_const x a).add (h2.const_mul b)).add (h4.const_mul c)).deriv
    change deriv (((fun _ : ℝ => a) + (fun x : ℝ => b*x^2)) + (fun x : ℝ => c*x^4)) x = _
    simpa only [zero_add] using hd
  rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one, h]
  have h3 : HasDerivAt (fun x : ℝ => x^3) (3*z^2) z := by
    simpa using hasDerivAt_pow 3 z
  have hId : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
  change deriv ((fun x : ℝ => b*(2*x)) + (fun x : ℝ => c*(4*x^3))) z = _
  rw [(((hId.const_mul 2).const_mul b).add ((h3.const_mul 4).const_mul c)).deriv]
  ring

/-- An exact local solution of the affine-profile Grad–Shafranov PDE.
The PDE holds for all heights and on a common open radial interval. -/
theorem exactCircularReference_gradShafranov_exists
    (p₁ f₁ p₂ k a₂ ap₂ a₄ : ℝ) :
    ∃ A : ℝ → ℝ → ℝ,
      A 1 0 = 0 ∧ deriv (fun R => A R 0) 1 = 0 ∧
      (∀ Z, A 1 Z = a₂ * Z^2+a₄ * Z^4 ∧ deriv (fun R => A R Z) 1 = ap₂ * Z^2) ∧
      ∀ᶠ R in 𝓝 (1 : ℝ), ∀ Z,
        ContDiffAt ℝ ∞ (fun x => A x Z) R ∧
        iteratedDeriv 2 (fun x => A x Z) R - deriv (fun x => A x Z) R/R +
            iteratedDeriv 2 (A R) Z = -R^2*(p₁+p₂*A R Z)-(f₁+k*A R Z) := by
  obtain ⟨f₀,f₂,f₄,h₀,h₀',h₂,h₂',h₄,h₄',h⟩ :=
    exactCircularReference_radial_exists p₁ f₁ p₂ k a₂ ap₂ a₄
  refine ⟨fun R Z => f₀ R+f₂ R*Z^2+f₄ R*Z^4, ?_, ?_, ?_, ?_⟩
  · simp [h₀]
  · simpa using h₀'
  · intro Z
    have hevent := h.self_of_nhds
    have hd₀ := hevent.1.differentiableAt (by simp)
    have hd₂ := hevent.2.1.differentiableAt (by simp)
    have hd₄ := hevent.2.2.1.differentiableAt (by simp)
    refine ⟨by simp [h₀,h₂,h₄], ?_⟩
    have hd := ((hd₀.hasDerivAt.add (hd₂.hasDerivAt.mul_const (Z^2))).add
      (hd₄.hasDerivAt.mul_const (Z^4))).deriv
    change deriv ((f₀ + (f₂ · * Z^2)) + (f₄ · * Z^4)) 1 = _
    simpa only [h₀', h₂', h₄', zero_mul, zero_add, add_zero] using hd
  · filter_upwards [h] with R hR Z
    obtain ⟨hr₀,hr₂,hr₄,hEq₀,hEq₂,hEq₄⟩ := hR
    refine ⟨(hr₀.add (hr₂.mul contDiffAt_const)).add (hr₄.mul contDiffAt_const), ?_⟩
    have h0 : ContDiffAt ℝ 2 f₀ R := hr₀.of_le (by simp)
    have h2 : ContDiffAt ℝ 2 f₂ R := hr₂.of_le (by simp)
    have h4 : ContDiffAt ℝ 2 f₄ R := hr₄.of_le (by simp)
    have dd₀ := h0.differentiableAt (by norm_num)
    have dd₂ := h2.differentiableAt (by norm_num)
    have dd₄ := h4.differentiableAt (by norm_num)
    have hRadialFirst :
        deriv (fun x => f₀ x + f₂ x*Z^2 + f₄ x*Z^4) R =
        deriv f₀ R + deriv f₂ R*Z^2 + deriv f₄ R*Z^4 :=
      ((dd₀.hasDerivAt.add (dd₂.hasDerivAt.mul_const (Z^2))).add
        (dd₄.hasDerivAt.mul_const (Z^4))).deriv
    have hRadialSecond :
        iteratedDeriv 2 (fun x => f₀ x + f₂ x*Z^2 + f₄ x*Z^4) R =
        iteratedDeriv 2 f₀ R + iteratedDeriv 2 f₂ R*Z^2 + iteratedDeriv 2 f₄ R*Z^4 := by
      change iteratedDeriv 2 ((f₀ + (f₂ · * Z^2)) + (f₄ · * Z^4)) R = _
      rw [iteratedDeriv_add (f := f₀ + (f₂ · * Z^2)) (h0.add (h2.mul contDiffAt_const))
          (g := (f₄ · * Z^4)) (h4.mul contDiffAt_const),
        iteratedDeriv_add h0 (g := (f₂ · * Z^2)) (h2.mul contDiffAt_const),
        iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field]
    have hHeightSecond := heightSecondDeriv (f₀ R) (f₂ R) (f₄ R) Z
    rw [hRadialSecond, hHeightSecond, hRadialFirst]
    unfold gradShafranovRadial at hEq₀ hEq₂ hEq₄
    linear_combination hEq₀ + Z^2*hEq₂ + Z^4*hEq₄

end

end GarrenBoozer
