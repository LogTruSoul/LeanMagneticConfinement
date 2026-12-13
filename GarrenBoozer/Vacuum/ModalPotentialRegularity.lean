import GarrenBoozer.Vacuum.PeriodicCurlReduction

open Filter Topology

namespace GarrenBoozer.Vacuum

open Geometry NearAxis AddCircle

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Two `Cⁿ` meridional partial derivatives of a differentiable function
give a `Cⁿ⁺¹` function on the meridional plane. -/
theorem contDiffAt_of_meridionalPartials {n : ℕ} {f g₀ g₁ : Transverse → ℂ} {w : Transverse}
    (hD : ∀ᶠ v in 𝓝 w, DifferentiableAt ℝ f v)
    (h₀ : meridionalPartial f 0 =ᶠ[𝓝 w] g₀) (h₁ : meridionalPartial f 1 =ᶠ[𝓝 w] g₁)
    (hG₀ : ContDiffAt ℝ n g₀ w) (hG₁ : ContDiffAt ℝ n g₁ w) : ContDiffAt ℝ (n+1) f w := by
  let L (i : Fin 2) := ContinuousLinearMap.smulRightL ℝ Transverse ℂ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i)
  let D : Transverse → Transverse →L[ℝ] ℂ := fun v => L 0 (g₀ v) + L 1 (g₁ v)
  have hS : ContDiffAt ℝ n D w :=
    ((L 0).contDiff.contDiffAt.comp w hG₀).add ((L 1).contDiff.contDiffAt.comp w hG₁)
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨D,?_,hS⟩
  have hDD : ∀ᶠ v in 𝓝 w, HasFDerivAt f (D v) v := by
    filter_upwards [hD,h₀,h₁] with v hv hp₀ hp₁
    convert hv.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro p
    change p 0 • g₀ v + p 1 • g₁ v = fderiv ℝ f v p
    have hExpansion : p = p 0 • transverseBasis 0 + p 1 • transverseBasis 1 := by
      ext i
      fin_cases i <;> simp [transverseBasis]
    calc
      _ = (fderiv ℝ f v) (p 0 • transverseBasis 0 + p 1 • transverseBasis 1) := by
        rw [map_add,map_smul,map_smul,← hp₀,← hp₁]
        rfl
      _ = _ := congrArg (fderiv ℝ f v) hExpansion.symm
  exact ⟨{v | HasFDerivAt f (D v) v},hDD,fun _ hv => hv⟩

/-- Vacuum closure gains a meridional derivative of the angular mode.
Third-order meridional covector modes supply fourth-order modal regularity
of the angular covector, without a fourth-order angular trace hypothesis. -/
theorem angularMode_regular_of_meridional {m : ℤ} {B : Vec3 ℝ → Vec3 ℝ}
    (A : Fin 3 → Transverse → ToroidalTrace)
    (hMerid : ∀ i : Fin 2, ContDiffAt ℝ 3 (traceMode m (A i.castSucc)) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, DifferentiableAt ℝ (A 2) w)
    (hLift : ∀ᶠ v : Transverse in 𝓝 0, ∀ (j : Fin 3) (s : ℝ),
      A j v (s : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent B j (transverseSlice s v) : ℂ))
    (hVac : ∀ᶠ w : Transverse in 𝓝 0, ∀ s : ℝ,
      DifferentiableAt ℝ B (centeredCylindricalChart (transverseSlice s w)) ∧
        curl B (centeredCylindricalChart (transverseSlice s w)) = 0) :
    ContDiffAt ℝ 4 (traceMode m (A 2)) 0 := by
  let d := (m : ℂ)*Complex.I
  have hL : ∀ᶠ v : Transverse in 𝓝 0, ∀ᶠ w in 𝓝 v, ∀ (j : Fin 3) (s : ℝ),
      A j w (s : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent B j (transverseSlice s w) : ℂ) :=
    eventually_eventually_nhds.2 hLift
  have hP (i : Fin 2) : meridionalPartial (traceMode m (A 2)) i =ᶠ[𝓝 0]
      fun w => d * traceMode m (A i.castSucc) w := by
    filter_upwards [hA,hL,hVac] with w hw hLiftw hv
    exact modal_closedness_of_physical_curl m w A hw hLiftw (fun s => (hv s).1) (fun s => (hv s).2) i
  have hD : ∀ᶠ w : Transverse in 𝓝 0, DifferentiableAt ℝ (traceMode m (A 2)) w := by
    filter_upwards [hA] with w hw
    let L := (fourierCoefficientCLM m : ToroidalTrace →L[ℂ] ℂ).restrictScalars ℝ
    exact L.differentiableAt.comp w hw
  exact contDiffAt_of_meridionalPartials (n := 3) hD (hP 0) (hP 1)
    (contDiffAt_const.mul (hMerid 0)) (contDiffAt_const.mul (hMerid 1))

/-- The genuine periodic vacuum modal potential requires only third-order
regularity of the meridional covector modes and first derivatives of the
periodic traces. -/
theorem modalPotential_of_periodic_vacuum_of_meridional_regular (m : ℤ) (hm : m ≠ 0)
    {B : Vec3 ℝ → Vec3 ℝ} (A : Fin 3 → Transverse → ToroidalTrace)
    (hMerid : ∀ i : Fin 2, ContDiffAt ℝ 3 (traceMode m (A i.castSucc)) 0)
    (hA : ∀ᶠ w : Transverse in 𝓝 0, ∀ j, DifferentiableAt ℝ (A j) w)
    (hLift : ∀ᶠ v : Transverse in 𝓝 0, ∀ (j : Fin 3) (s : ℝ),
      A j v (s : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent B j (transverseSlice s v) : ℂ))
    (hVac : ∀ᶠ w : Transverse in 𝓝 0, ∀ s : ℝ,
      DifferentiableAt ℝ B (centeredCylindricalChart (transverseSlice s w)) ∧
        curl B (centeredCylindricalChart (transverseSlice s w)) = 0 ∧
        divergence B (centeredCylindricalChart (transverseSlice s w)) = 0) :
    let d := (m : ℂ)*Complex.I
    let V := fun w => traceMode m (A 2) w / d
    ContDiffAt ℝ 4 V 0 ∧ meridionalPartial V 0 =ᶠ[𝓝 0] traceMode m (A 0) ∧
      meridionalPartial V 1 =ᶠ[𝓝 0] traceMode m (A 1) ∧
      complexModalEquation ((m : ℝ)^2) V =ᶠ[𝓝 0] 0 := by
  have hSmooth := angularMode_regular_of_meridional A hMerid (hA.mono (fun _ hw => hw 2)) hLift
    (hVac.mono (fun _ hw s => ⟨(hw s).1,(hw s).2.1⟩))
  exact modalPotential_of_periodic_vacuum_of_modalRegular m hm A hSmooth hA hLift hVac

end GarrenBoozer.Vacuum
