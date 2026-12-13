import GarrenBoozer.Vacuum.BoozerLinePaths

open Set

namespace GarrenBoozer.Vacuum

open Geometry Matrix

/-- The explicit Cartesian orbit of a pure toroidal reference field with
unit angular speed. -/
theorem pureToroidalReferenceLine_rotation {q : ℝ → Vec3 ℝ}
    (hQ : ∀ t, HasDerivAt q ![-q t 1,q t 0,0] t) :
    ∀ t, q t = ![Real.cos t * q 0 0 - Real.sin t * q 0 1,
      Real.sin t * q 0 0 + Real.cos t * q 0 1,q 0 2] := by
  let X := fun t => radialInFrame t (q t)
  let Y := fun t => tangentialInFrame t (q t)
  have hD (t : ℝ) (i : Fin 3) := hasDerivAt_pi.mp (hQ t) i
  have hX (t : ℝ) : HasDerivAt X 0 t := by
    apply (((Real.hasDerivAt_cos t).mul (hD t 0)).add ((Real.hasDerivAt_sin t).mul (hD t 1))).congr_deriv
    simp
  have hY (t : ℝ) : HasDerivAt Y 0 t := by
    apply ((((Real.hasDerivAt_sin t).neg).mul (hD t 0)).add ((Real.hasDerivAt_cos t).mul (hD t 1))).congr_deriv
    simp
  have hZ (t : ℝ) : HasDerivAt (fun s => q s 2) 0 t := hD t 2
  have hInitX (t : ℝ) : X t = X 0 :=
    is_const_of_deriv_eq_zero (fun s => (hX s).differentiableAt) (fun s => (hX s).deriv) _ _
  have hInitY (t : ℝ) : Y t = Y 0 :=
    is_const_of_deriv_eq_zero (fun s => (hY s).differentiableAt) (fun s => (hY s).deriv) _ _
  have hInitZ (t : ℝ) : q t 2 = q 0 2 :=
    is_const_of_deriv_eq_zero (fun s => (hZ s).differentiableAt) (fun s => (hZ s).deriv) _ _
  have hCoord₀ (t : ℝ) : q t 0 = Real.cos t * X t - Real.sin t * Y t := by
    dsimp [X,Y,radialInFrame,tangentialInFrame]
    linear_combination -(q t 0) * Real.sin_sq_add_cos_sq t
  have hCoord₁ (t : ℝ) : q t 1 = Real.sin t * X t + Real.cos t * Y t := by
    dsimp [X,Y,radialInFrame,tangentialInFrame]
    linear_combination -(q t 1) * Real.sin_sq_add_cos_sq t
  intro t
  ext i
  fin_cases i
  · have h := hCoord₀ t
    rw [hInitX t,hInitY t] at h
    simpa [X,Y,radialInFrame,tangentialInFrame] using h
  · have h := hCoord₁ t
    rw [hInitX t,hInitY t] at h
    simpa [X,Y,radialInFrame,tangentialInFrame] using h
  · exact hInitZ t

/-- A toroidal reference orbit closes after one geometric angular period. -/
theorem pureToroidalReferenceLine_periodic {q : ℝ → Vec3 ℝ}
    (hQ : ∀ t, HasDerivAt q ![-q t 1,q t 0,0] t) :
    Function.Periodic q (2 * Real.pi) := by
  intro t
  rw [pureToroidalReferenceLine_rotation hQ (t+2*Real.pi),pureToroidalReferenceLine_rotation hQ t,
    Real.cos_add_two_pi,Real.sin_add_two_pi]

/-- A periodic injective Boozer section over the pure toroidal reference
field has integral relative pitch at every non-axis transverse label. -/
theorem referenceBoozerPitch_integer {chart : Vec3 ℝ → Vec3 ℝ} {u v rate anchor : ℝ}
    (hOff : u^2+v^2 ≠ 0)
    (hPeriod : ∀ a b, Function.Periodic (fun t => chart ![a,b,t]) (2*Real.pi))
    (hInj : Function.Injective (fun p : ℝ × ℝ => chart ![p.1,p.2,anchor]))
    (hReference : ∀ t : ℝ,
      let q := chart ∘ boozerLineCoordinates u v rate anchor
      HasDerivAt q ![-q t 1,q t 0,0] t) :
    ∃ k : ℤ, rate = k := by
  have hReturn := pureToroidalReferenceLine_periodic hReference anchor
  let a := boozerLineCoordinates u v rate anchor (anchor+2*Real.pi)
  have hA : a = ![a 0,a 1,anchor+2*Real.pi] := by
    ext i
    fin_cases i <;> simp [a,boozerLineCoordinates]
  have hAnchor : boozerLineCoordinates u v rate anchor anchor = ![u,v,anchor] := by
    simp [boozerLineCoordinates]
  change chart a = chart (boozerLineCoordinates u v rate anchor anchor) at hReturn
  rw [hA,hAnchor,show chart ![a 0,a 1,anchor+2*Real.pi] = chart ![a 0,a 1,anchor] from
    hPeriod (a 0) (a 1) anchor] at hReturn
  have hEq : (a 0,a 1) = (u,v) := hInj hReturn
  exact boozerLine_rate_integer_of_return hOff (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)

/-- The toroidal reference field in fixed Cartesian coordinates. -/
noncomputable def cartesianToroidalReference (p : Vec3 ℝ) : Vec3 ℝ :=
  (p 0 ^ 2 + p 1 ^ 2)⁻¹ • ![-p 1,p 0,0]

/-- The normalized Boozer directional law gives the rotating Cartesian
reference orbit, and periodicity makes the relative pitch integral. -/
theorem referenceBoozerPitch_integer_of_toroidal_chart {chart : Vec3 ℝ → Vec3 ℝ}
    {ι I G : ℝ → ℝ} {β b : Vec3 ℝ → ℝ} {B₀ N u v anchor : ℝ}
    (hOff : u^2+v^2 ≠ 0)
    (hPeriod : ∀ u v, Function.Periodic (fun t => chart ![u,v,t]) (2*Real.pi))
    (hInj : Function.Injective (fun p : ℝ × ℝ => chart ![p.1,p.2,anchor]))
    (hGeom : ∀ t : ℝ,
      let a := boozerLineCoordinates u v (ι (B₀*(u^2+v^2)/2)-N) anchor t
      let q := chart a
      let c := evaluateDiskCoordinates a B₀ N ι I G β b
      DifferentiableAt ℝ chart a ∧ q 0 ^ 2 + q 1 ^ 2 ≠ 0 ∧
      c.I = 0 ∧ c.Gcov = 1 ∧ c.b^2 = (q 0 ^ 2 + q 1 ^ 2)⁻¹ ∧
      fderiv ℝ chart a c.direction = c.T • cartesianToroidalReference q) :
    ∃ k : ℤ, ι (B₀*(u^2+v^2)/2)-N = k := by
  apply referenceBoozerPitch_integer hOff hPeriod hInj
  intro t
  obtain ⟨hC,hR,hI,hG,hb,hDir⟩ := hGeom t
  have hD := boozerLine_tangent_of_contravariant
    (B := cartesianToroidalReference) (u := u) (v := v) (anchor := anchor) (σ := t) hC hDir
  apply hD.congr_deriv
  let rate := ι (B₀*(u^2+v^2)/2)-N
  let a := boozerLineCoordinates u v rate anchor t
  let q := chart a
  let c := evaluateDiskCoordinates a B₀ N ι I G β b
  have hT : c.T = q 0 ^ 2 + q 1 ^ 2 := by
    change (c.Gcov + c.iota * c.I) / c.b^2 = _
    rw [hI,hG,hb,mul_zero,add_zero,one_div,inv_inv]
  change c.T • cartesianToroidalReference q = _
  rw [hT,cartesianToroidalReference,smul_smul,mul_inv_cancel₀ hR,one_smul]
  rfl

/-- Continuity on a connected flux interval makes the integral reference
pitch constant, so a single integer change of helicity applies. -/
theorem referenceBoozerPitch_eqOn_integer {α : Type*} [TopologicalSpace α]
    {s : Set α} {rate : α → ℝ} {x₀ : α} (hs : IsPreconnected s) (h₀ : x₀ ∈ s)
    (hC : ContinuousOn rate s) (hInt : ∀ x ∈ s, ∃ k : ℤ, rate x = k) :
    ∃ k : ℤ, ∀ x ∈ s, rate x = k := by
  obtain ⟨k,hk⟩ := hInt x₀ h₀
  have hNoAscending (a b : α) (ha : a ∈ s) (hb : b ∈ s) : ¬ rate a < rate b := by
    intro hlt
    obtain ⟨ma,hma⟩ := hInt a ha
    obtain ⟨mb,hmb⟩ := hInt b hb
    have hAB : ma < mb := by exact_mod_cast (show (ma : ℝ) < (mb : ℝ) from hma ▸ hmb ▸ hlt)
    have hGap : (ma : ℝ)+1 ≤ (mb : ℝ) := by exact_mod_cast (show ma+1 ≤ mb by omega)
    have hMid : (ma : ℝ)+(1/2) ∈ Icc (rate a) (rate b) :=
      ⟨by rw [hma]; linarith,by rw [hmb]; linarith⟩
    obtain ⟨c,hc,hcEq⟩ := hs.intermediate_value ha hb hC hMid
    obtain ⟨mc,hmc⟩ := hInt c hc
    have hL : ma < mc := by
      exact_mod_cast (show (ma : ℝ) < (mc : ℝ) by linarith)
    have hU : mc < ma+1 := by
      exact_mod_cast (show (mc : ℝ) < (ma : ℝ) + 1 by linarith)
    omega
  exact ⟨k,fun x hx => (le_antisymm (le_of_not_gt (hNoAscending x₀ x h₀ hx))
    (le_of_not_gt (hNoAscending x x₀ hx h₀))).trans hk⟩

/-- The integer change of disk helicity is a rotation of the transverse
labels in the original toroidal angle. -/
noncomputable def changeDiskHelicity (k : ℤ) (a : Vec3 ℝ) : Vec3 ℝ :=
  boozerLineCoordinates (a 0) (a 1) (-(k : ℝ)) 0 (a 2)

theorem changeDiskHelicity_periodic (k : ℤ) (u v : ℝ) (i : Fin 2) :
    Function.Periodic (fun s => changeDiskHelicity k ![u,v,s] i.castSucc) (2*Real.pi) := by
  intro s
  have hAngle : -(k : ℝ) * (s+2*Real.pi) = -(k : ℝ)*s + ((-k : ℤ) : ℝ)*(2*Real.pi) := by
    push_cast
    ring
  have hCos : Real.cos (-(k : ℝ)*(s+2*Real.pi)) = Real.cos (-(k : ℝ)*s) := by
    rw [hAngle,Real.cos_add_int_mul_two_pi]
  have hSin : Real.sin (-(k : ℝ)*(s+2*Real.pi)) = Real.sin (-(k : ℝ)*s) := by
    rw [hAngle,Real.sin_add_int_mul_two_pi]
  fin_cases i
  · change u * Real.cos (-(k : ℝ)*((s+2*Real.pi)-0)) - v * Real.sin (-(k : ℝ)*((s+2*Real.pi)-0)) =
      u * Real.cos (-(k : ℝ)*(s-0)) - v * Real.sin (-(k : ℝ)*(s-0))
    simp only [sub_zero,hCos,hSin]
  · change u * Real.sin (-(k : ℝ)*((s+2*Real.pi)-0)) + v * Real.cos (-(k : ℝ)*((s+2*Real.pi)-0)) =
      u * Real.sin (-(k : ℝ)*(s-0)) + v * Real.cos (-(k : ℝ)*(s-0))
    simp only [sub_zero,hCos,hSin]

theorem changeDiskHelicity_line (k : ℤ) (u v rate s : ℝ) :
    changeDiskHelicity k (boozerLineCoordinates u v rate 0 s) =
      boozerLineCoordinates u v (rate-k) 0 s := by
  have hAngle : (rate-(k : ℝ))*s = rate*s + (-(k : ℝ))*s := by ring
  ext i
  fin_cases i <;> simp [changeDiskHelicity,boozerLineCoordinates,hAngle,Real.cos_add,Real.sin_add] <;> ring

theorem changeDiskHelicity_inverse (k : ℤ) (a : Vec3 ℝ) :
    changeDiskHelicity (-k) (changeDiskHelicity k a) = a := by
  change changeDiskHelicity (-k) (boozerLineCoordinates (a 0) (a 1) (-(k : ℝ)) 0 (a 2)) = a
  rw [changeDiskHelicity_line]
  ext i
  fin_cases i <;> simp [boozerLineCoordinates]

theorem changeDiskHelicity_contDiff (k : ℤ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (changeDiskHelicity k) := by
  rw [contDiff_pi]
  intro i
  have h (j : Fin 3) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff (n := n)
  fin_cases i <;> simp [changeDiskHelicity,boozerLineCoordinates] <;> fun_prop

theorem changeDiskHelicity_diskPsi (k : ℤ) (B₀ : ℝ) (a : Vec3 ℝ) :
    diskPsi B₀ (changeDiskHelicity k a) = diskPsi B₀ a :=
  boozerLineCoordinates_flux B₀ (a 0) (a 1) (-(k : ℝ)) 0 (a 2)

@[simp] theorem changeDiskHelicity_phi (k : ℤ) (a : Vec3 ℝ) : changeDiskHelicity k a 2 = a 2 := rfl

private theorem boozerLineCoordinates_phi (u v rate anchor s : ℝ) :
    boozerLineCoordinates u v rate anchor s 2 = s := rfl

private theorem changeDiskHelicity_line_at (k : ℤ) (u v rate anchor s : ℝ) :
    let a := changeDiskHelicity k ![u,v,anchor]
    changeDiskHelicity k (boozerLineCoordinates u v rate anchor s) =
      boozerLineCoordinates (a 0) (a 1) (rate-k) anchor s := by
  let x := rate*(s-anchor)
  let y := -(k : ℝ)*s
  let a := -(k : ℝ)*anchor
  let b := (rate-(k : ℝ))*(s-anchor)
  have hAngle : b = x+y-a := by dsimp [x,y,a,b]; ring
  have hSum : a+b = x+y := by rw [hAngle]; ring
  have hc := congrArg Real.cos hSum
  have hs := congrArg Real.sin hSum
  rw [Real.cos_add,Real.cos_add] at hc
  rw [Real.sin_add,Real.sin_add] at hs
  intro q
  ext i
  fin_cases i
  · simp only [q,changeDiskHelicity,boozerLineCoordinates,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,sub_zero]
    change (u*Real.cos x-v*Real.sin x)*Real.cos y-(u*Real.sin x+v*Real.cos x)*Real.sin y =
      (u*Real.cos a-v*Real.sin a)*Real.cos b-(u*Real.sin a+v*Real.cos a)*Real.sin b
    linear_combination -u*hc + v*hs
  · simp only [q,changeDiskHelicity,boozerLineCoordinates,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,sub_zero]
    change (u*Real.cos x-v*Real.sin x)*Real.sin y+(u*Real.sin x+v*Real.cos x)*Real.cos y =
      (u*Real.cos a-v*Real.sin a)*Real.sin b+(u*Real.sin a+v*Real.cos a)*Real.cos b
    linear_combination -u*hs-v*hc
  · change changeDiskHelicity k (boozerLineCoordinates u v rate anchor s) (2 : Fin 3) =
      boozerLineCoordinates (q 0) (q 1) (rate-k) anchor s (2 : Fin 3)
    rw [changeDiskHelicity_phi,boozerLineCoordinates_phi,boozerLineCoordinates_phi]

/-- The integer helicity change subtracts that integer from the exact
contravariant transverse rate. -/
theorem fderiv_changeDiskHelicity_direction (k : ℤ) (rate : ℝ) (a : Vec3 ℝ) :
    let q := changeDiskHelicity k a
    fderiv ℝ (changeDiskHelicity k) a ![-rate*a 1,rate*a 0,1] =
      ![-(rate-k)*q 1,(rate-k)*q 0,1] := by
  let s := a 2
  let γ := boozerLineCoordinates (a 0) (a 1) rate s
  let q := changeDiskHelicity k a
  have hStart : γ s = a := by
    ext i
    fin_cases i <;> simp [γ,s,boozerLineCoordinates]
  have hγ := hasDerivAt_boozerLineCoordinates (a 0) (a 1) rate s s
  have hγ' : HasDerivAt γ ![-rate*a 1,rate*a 0,1] s := by
    dsimp only at hγ
    change HasDerivAt γ ![-rate*γ s 1,rate*γ s 0,1] s at hγ
    rwa [hStart] at hγ
  have hFAt : DifferentiableAt ℝ (changeDiskHelicity k) a :=
    ((changeDiskHelicity_contDiff k (n := 1)).differentiable (by norm_num)) a
  have hF := hFAt.hasFDerivAt.comp_hasDerivAt_of_eq s hγ' hStart.symm
  have hEq : changeDiskHelicity k ∘ γ = boozerLineCoordinates (q 0) (q 1) (rate-k) s := by
    funext t
    have ha : (![a 0,a 1,s] : Vec3 ℝ) = a := by
      ext i
      fin_cases i <;> simp [s]
    have h := changeDiskHelicity_line_at k (a 0) (a 1) rate s t
    dsimp only at h
    rw [ha] at h
    exact h
  rw [hEq] at hF
  let γ' := boozerLineCoordinates (q 0) (q 1) (rate-k) s
  have hEndStart (i : Fin 2) : γ' s i.castSucc = q i.castSucc := by
    fin_cases i <;> simp [γ',boozerLineCoordinates]
  have hEnd' : HasDerivAt (boozerLineCoordinates (q 0) (q 1) (rate-k) s) ![-(rate-k)*q 1,(rate-k)*q 0,1] s := by
    have hEnd := hasDerivAt_boozerLineCoordinates (q 0) (q 1) (rate-k) s s
    change HasDerivAt γ' ![-(rate-k)*γ' s 1,(rate-k)*γ' s 0,1] s at hEnd
    rwa [show γ' s 0 = q 0 from hEndStart 0,show γ' s 1 = q 1 from hEndStart 1] at hEnd
  exact hF.unique hEnd'

end GarrenBoozer.Vacuum
