import GarrenBoozer.Vacuum.PeriodicAngle

open Filter Topology

namespace GarrenBoozer.Vacuum

open Geometry Matrix

noncomputable def geometricChartAngle {E : Type*} (chart : E × ℝ → Vec3 ℝ) (p : E × ℝ) : ℝ :=
  p.2 + Real.arctan (tangentialInFrame p.2 (chart p) / radialInFrame p.2 (chart p))

noncomputable def geometricChartRadius {E : Type*} (chart : E × ℝ → Vec3 ℝ) (p : E × ℝ) : ℝ :=
  let s := periodicAngularInverse (geometricChartAngle chart) p
  let q := chart (p.1,s)
  Real.sqrt ((radialInFrame s q)^2 + (tangentialInFrame s q)^2)

noncomputable def geometricChartHeight {E : Type*} (chart : E × ℝ → Vec3 ℝ) (p : E × ℝ) : ℝ :=
  chart (p.1,periodicAngularInverse (geometricChartAngle chart) p) 2

/-- A periodic Cartesian chart aligned with the reference angle on a
positive-radius circular slice admits periodic geometric-angle meridional
coordinates on a common neighborhood of that slice. The angular change
keeps the entire parameter and transverse label vector fixed. -/
theorem geometricChartCoordinates_of_periodic_cartesian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {chart : E × ℝ → Vec3 ℝ} {x₀ : E} {r z : ℝ}
    (hr : 0 < r) (hC : ∀ t, ContDiffAt ℝ 2 chart (x₀,t))
    (hPeriod : ∀ x, Function.Periodic (fun t => chart (x,t)) (2 * Real.pi))
    (hRef : ∀ t, chart (x₀,t) = r • circleRadial t + z • basisPhi) :
    let R := geometricChartRadius chart
    let Z := geometricChartHeight chart
    let angle := geometricChartAngle chart
    let label := periodicAngularInverse angle
    (∀ t, ContDiffAt ℝ 2 R (x₀,t) ∧ ContDiffAt ℝ 2 Z (x₀,t) ∧
      R (x₀,t) = r ∧ Z (x₀,t) = z ∧ label (x₀,t) = t ∧ angle (x₀,t) = t ∧
      ContDiffAt ℝ 2 label (x₀,t) ∧ ContDiffAt ℝ 2 angle (x₀,t) ∧
      fderiv ℝ angle (x₀,t) (0,1) = 1) ∧
    (∀ᶠ x in 𝓝 x₀, Function.Periodic (fun t => R (x,t)) (2 * Real.pi) ∧
      Function.Periodic (fun t => Z (x,t)) (2 * Real.pi) ∧
      ∀ t, 0 < R (x,t) ∧ chart (x,label (x,t)) = R (x,t) • circleRadial t + Z (x,t) • basisPhi ∧
        angle (x,label (x,t)) = t ∧ label (x,angle (x,t)) = t) := by
  let P := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  let X : E × ℝ → ℝ := fun p => radialInFrame p.2 (chart p)
  let Y : E × ℝ → ℝ := fun p => tangentialInFrame p.2 (chart p)
  let radius : E × ℝ → ℝ := fun p => Real.sqrt (X p ^ 2 + Y p ^ 2)
  let height : E × ℝ → ℝ := fun p => chart p 2
  let angle := geometricChartAngle chart
  have hXref (t : ℝ) : X (x₀,t) = r := by
    simp [X,radialInFrame,hRef t,circleRadial,basisPhi,smul_eq_mul]
    linear_combination r * Real.sin_sq_add_cos_sq t
  have hYref (t : ℝ) : Y (x₀,t) = 0 := by
    simp [Y,tangentialInFrame,hRef t,circleRadial,basisPhi,smul_eq_mul]
    ring
  have hRref (t : ℝ) : radius (x₀,t) = r := by
    simp [radius,hXref,hYref,Real.sqrt_sq hr.le]
  have hZref (t : ℝ) : height (x₀,t) = z := by simp [height,hRef t,circleRadial,basisPhi,smul_eq_mul]
  have hAref (t : ℝ) : angle (x₀,t) = t := by
    change t + Real.arctan (Y (x₀,t) / X (x₀,t)) = t
    simp [hYref]
  have hp (t : ℝ) (i : Fin 3) := contDiffAt_pi.mp (hC t) i
  have hX (t : ℝ) : ContDiffAt ℝ 2 X (x₀,t) := by dsimp [X,radialInFrame]; fun_prop
  have hY (t : ℝ) : ContDiffAt ℝ 2 Y (x₀,t) := by dsimp [Y,tangentialInFrame]; fun_prop
  have hRad (t : ℝ) : ContDiffAt ℝ 2 radius (x₀,t) := by
    exact (((hX t).pow 2).add ((hY t).pow 2)).sqrt (by simp [hXref,hYref,hr.ne'])
  have hAngle (t : ℝ) : ContDiffAt ℝ 2 angle (x₀,t) := by
    exact contDiff_snd.contDiffAt.add (((hY t).div (hX t) (by rw [hXref]; exact hr.ne')).arctan)
  have hXperiod (x : E) (t : ℝ) : X (x,t+P) = X (x,t) := by
    change radialInFrame (t+P) (chart (x,t+P)) = radialInFrame t (chart (x,t))
    rw [show chart (x,t+P) = chart (x,t) from hPeriod x t]
    simp [radialInFrame,P,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hYperiod (x : E) (t : ℝ) : Y (x,t+P) = Y (x,t) := by
    change tangentialInFrame (t+P) (chart (x,t+P)) = tangentialInFrame t (chart (x,t))
    rw [show chart (x,t+P) = chart (x,t) from hPeriod x t]
    simp [tangentialInFrame,P,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hAperiod (x : E) (t : ℝ) : angle (x,t+P) = angle (x,t)+P := by
    change t+P+Real.arctan (Y (x,t+P) / X (x,t+P)) = t+Real.arctan (Y (x,t) / X (x,t))+P
    rw [hXperiod,hYperiod]
    ring
  have hAderiv (t : ℝ) : fderiv ℝ angle (x₀,t) (0,1) = 1 := by
    have hSlice : HasDerivAt (fun s : ℝ => (x₀,s)) ((0 : E),(1 : ℝ)) t := by
      simpa using (hasDerivAt_const t x₀).prodMk (hasDerivAt_id t)
    have hAd := ((hAngle t).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hSlice
    rw [← hAd.deriv]
    change deriv (fun s => angle (x₀,s)) t = 1
    rw [show (fun s => angle (x₀,s)) = id from funext hAref,deriv_id]
  have hPositive : ∀ᶠ x in 𝓝 x₀, ∀ t, 0 < X (x,t) :=
    eventually_forall_of_periodic (predicate := fun p => 0 < X p) hP
      (fun x t => congrArg (0 < ·) (hXperiod x t))
      (fun t => (hX t).continuousAt.eventually (Ioi_mem_nhds ((hXref t).symm ▸ hr)))
  let label := periodicAngularInverse angle
  have hApos (t : ℝ) : 0 < fderiv ℝ angle (x₀,t) (0,1) := by rw [hAderiv]; norm_num
  obtain ⟨hInv,hLabel⟩ := periodicAngularInverse_glues hP hAperiod
    (eventually_positive_angularDerivative hP hAperiod hAngle hApos) hAngle
  let Q : E × ℝ → E × ℝ := fun p => (p.1,label p)
  have hLabelref (t : ℝ) : label (x₀,t) = t := by
    simpa only [hAref] using (hInv.self_of_nhds t).1
  have hQref (t : ℝ) : Q (x₀,t) = (x₀,t) := by simp [Q,hLabelref]
  have hQ (t : ℝ) : ContDiffAt ℝ 2 Q (x₀,t) := contDiff_fst.contDiffAt.prodMk (hLabel t)
  refine ⟨?_,?_⟩
  · intro t
    have hRd : ContDiffAt ℝ 2 radius (Q (x₀,t)) := (hQref t).symm ▸ hRad t
    have hZd : ContDiffAt ℝ 2 height (Q (x₀,t)) := (hQref t).symm ▸ hp t 2
    refine ⟨hRd.comp _ (hQ t),hZd.comp _ (hQ t),?_,?_,hLabelref t,hAref t,hLabel t,hAngle t,hAderiv t⟩
    · exact (congrArg radius (hQref t)).trans (hRref t)
    · exact (congrArg height (hQref t)).trans (hZref t)
  · filter_upwards [hPositive,hInv] with x hx hL
    refine ⟨?_,?_,?_⟩
    · intro t
      change radius (x,label (x,t+P)) = radius (x,label (x,t))
      have hShift : label (x,t+P) = label (x,t)+P := (hL t).2.2
      rw [hShift]
      simp only [radius,hXperiod,hYperiod]
    · intro t
      change height (x,label (x,t+P)) = height (x,label (x,t))
      have hShift : label (x,t+P) = label (x,t)+P := (hL t).2.2
      rw [hShift]
      exact congrArg (fun p : Vec3 ℝ => p 2) (hPeriod x (label (x,t)))
    · intro t
      refine ⟨?_,?_,(hL t).1,(hL t).2.1⟩
      · change 0 < Real.sqrt (X (x,label (x,t)) ^ 2 + Y (x,label (x,t)) ^ 2)
        exact Real.sqrt_pos.2 (by have h := hx (label (x,t)); positivity)
      · have hEq := (cartesian_eq_angularFrame (q := chart (x,label (x,t)))
          (t := label (x,t)) (hx (label (x,t)))).symm
        change chart (x,label (x,t)) = radius (x,label (x,t)) •
          circleRadial (angle (x,label (x,t))) + height (x,label (x,t)) • basisPhi at hEq
        rw [(hL t).1] at hEq
        exact hEq

/-- Existence form of the periodic cylindrical section theorem. -/
theorem periodicCylindricalSection_of_cartesian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {chart : E × ℝ → Vec3 ℝ} {x₀ : E} {r z : ℝ}
    (hr : 0 < r) (hC : ∀ t, ContDiffAt ℝ 2 chart (x₀,t))
    (hPeriod : ∀ x, Function.Periodic (fun t => chart (x,t)) (2 * Real.pi))
    (hRef : ∀ t, chart (x₀,t) = r • circleRadial t + z • basisPhi) :
    ∃ R Z label angle : E × ℝ → ℝ,
      (∀ t, ContDiffAt ℝ 2 R (x₀,t) ∧ ContDiffAt ℝ 2 Z (x₀,t) ∧
        R (x₀,t) = r ∧ Z (x₀,t) = z ∧ label (x₀,t) = t ∧ angle (x₀,t) = t) ∧
      (∀ᶠ x in 𝓝 x₀, Function.Periodic (fun t => R (x,t)) (2 * Real.pi) ∧
        Function.Periodic (fun t => Z (x,t)) (2 * Real.pi) ∧
        ∀ t, 0 < R (x,t) ∧ chart (x,label (x,t)) = R (x,t) • circleRadial t + Z (x,t) • basisPhi ∧
          angle (x,label (x,t)) = t ∧ label (x,angle (x,t)) = t) := by
  obtain ⟨hBase,hPeriodic⟩ := geometricChartCoordinates_of_periodic_cartesian hr hC hPeriod hRef
  refine ⟨geometricChartRadius chart,geometricChartHeight chart,
    periodicAngularInverse (geometricChartAngle chart),geometricChartAngle chart,?_,hPeriodic⟩
  intro t
  obtain ⟨hR,hZ,hr0,hz0,hl0,ha0,_⟩ := hBase t
  exact ⟨hR,hZ,hr0,hz0,hl0,ha0⟩

end GarrenBoozer.Vacuum
