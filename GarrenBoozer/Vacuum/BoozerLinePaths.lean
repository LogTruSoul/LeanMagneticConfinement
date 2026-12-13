import GarrenBoozer.Vacuum.BoozerGeometricAngle
import GarrenBoozer.Geometry.BoozerResiduals

open Filter Topology

namespace GarrenBoozer.Vacuum

open Geometry Matrix

/-- A field-line segment in the Boozer disk, started at `(u,v)` at `anchor`.
The constant angular speed on the segment is the rotational transform minus
the chart helicity at its fixed flux. -/
noncomputable def boozerLineCoordinates (u v rate anchor σ : ℝ) : Vec3 ℝ :=
  let θ := rate * (σ - anchor)
  ![u * Real.cos θ - v * Real.sin θ, u * Real.sin θ + v * Real.cos θ, σ]

theorem boozerLineCoordinates_flux (B₀ u v rate anchor σ : ℝ) :
    diskPsi B₀ (boozerLineCoordinates u v rate anchor σ) = B₀ * (u^2 + v^2) / 2 := by
  unfold diskPsi boozerLineCoordinates
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  linear_combination (B₀ * (u ^ 2 + v ^ 2) / 2) *
    Real.sin_sq_add_cos_sq (rate * (σ - anchor))

theorem hasDerivAt_boozerLineCoordinates (u v rate anchor σ : ℝ) :
    let a := boozerLineCoordinates u v rate anchor σ
    HasDerivAt (boozerLineCoordinates u v rate anchor)
      (![ -rate * a 1, rate * a 0, 1 ] : Vec3 ℝ) σ := by
  have hθ : HasDerivAt (fun x : ℝ => rate * (x - anchor)) rate σ := by
    simpa using ((hasDerivAt_id σ).sub_const anchor).const_mul rate
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact (((hθ.cos.const_mul u).sub (hθ.sin.const_mul v)).congr_deriv (by
      simp [boozerLineCoordinates]; ring))
  · exact (((hθ.sin.const_mul u).add (hθ.cos.const_mul v)).congr_deriv (by
      simp [boozerLineCoordinates]; ring))
  · exact hasDerivAt_id σ

/-- The explicitly rotated segment followed through a Boozer disk chart is
tangent to the actual field at every point satisfying the contravariant
Boozer identity. The rotational transform is evaluated at the initial flux. -/
theorem boozerLine_tangent_of_contravariant {chart B : Vec3 ℝ → Vec3 ℝ}
    {ι I G : ℝ → ℝ} {β b : Vec3 ℝ → ℝ} {B₀ N u v anchor σ : ℝ} :
    let rate := ι (B₀ * (u^2+v^2) / 2) - N
    let a := boozerLineCoordinates u v rate anchor σ
    let c := evaluateDiskCoordinates a B₀ N ι I G β b
    DifferentiableAt ℝ chart a →
    fderiv ℝ chart a c.direction = c.T • B (chart a) →
    HasDerivAt (chart ∘ boozerLineCoordinates u v rate anchor) (c.T • B (chart a)) σ := by
  intro rate a c hChart hContra
  have hψ : diskPsi B₀ a = B₀ * (u^2+v^2) / 2 :=
    boozerLineCoordinates_flux B₀ u v rate anchor σ
  have hd : c.direction = ![-rate * a 1,rate * a 0,1] := by
    change ![-(ι (diskPsi B₀ a) - N) * a 1,(ι (diskPsi B₀ a) - N) * a 0,1] = _
    rw [hψ]
  have ha : HasDerivAt (boozerLineCoordinates u v rate anchor) c.direction σ := by
    rw [hd]
    exact hasDerivAt_boozerLineCoordinates u v rate anchor σ
  exact (hChart.hasFDerivAt.comp_hasDerivAt σ ha).congr_deriv hContra

/-- If a non-axis Boozer disk segment returns to its starting transverse
label after one toroidal period, its angular rotation rate is integral. -/
theorem boozerLine_rate_integer_of_return {u v rate anchor : ℝ} (hOff : u^2+v^2 ≠ 0)
    (hU : boozerLineCoordinates u v rate anchor (anchor + 2 * Real.pi) 0 = u)
    (hV : boozerLineCoordinates u v rate anchor (anchor + 2 * Real.pi) 1 = v) :
    ∃ k : ℤ, rate = k := by
  have hPeriod : anchor + 2 * Real.pi - anchor = 2 * Real.pi := by ring
  simp only [boozerLineCoordinates,Matrix.cons_val_zero,Matrix.cons_val_one,hPeriod] at hU hV
  have hCos : (u^2+v^2) * (Real.cos (rate * (2 * Real.pi)) - 1) = 0 := by
    linear_combination u * hU + v * hV
  rcases (Real.cos_eq_one_iff _).mp (sub_eq_zero.mp ((mul_eq_zero.mp hCos).resolve_left hOff)) with ⟨k,hk⟩
  refine ⟨k,?_⟩
  apply mul_right_cancel₀ (show (2 * Real.pi) ≠ 0 from by positivity)
  exact hk.symm

end GarrenBoozer.Vacuum
