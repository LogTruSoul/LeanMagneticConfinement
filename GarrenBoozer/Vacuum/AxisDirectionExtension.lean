import GarrenBoozer.Vacuum.PhysicalScale

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix Set Filter Topology

/-- The vacuum contravariant direction extends from the punctured disk
to its regular axis. Closure has already made the metric factor (G(0))
divided by the squared physical strength on every flux surface. -/
theorem CurrentFreeBoozerDiskAt.direction_of_punctured
    {B X : Vec3 ℝ → Vec3 ℝ} {I G ι : ℝ → ℝ} {β b : Vec3 ℝ → ℝ} {scale L : ℝ}
    (hL : 0 < L) (hDisk : CurrentFreeBoozerDiskAt B X I G β scale L)
    (hι : ContinuousWithinAt ι (Icc 0 L) 0)
    (hB₀ : ∀ φ : ℝ, B (X (transverseSlice φ 0)) ≠ 0)
    (hb₀ : ∀ φ : ℝ, ContinuousAt b (transverseSlice φ 0))
    (hPunctured : ∀ a : Vec3 ℝ, diskPsi scale a ∈ Ioo 0 L →
      let c := evaluateDiskCoordinates a scale 0 ι I G β b
      b a = Real.sqrt (B (X a) ⬝ᵥ B (X a)) ∧
        fderiv ℝ X a c.direction = c.T • B (X a)) :
    ∀ a : Vec3 ℝ, diskPsi scale a < L →
      let c := evaluateDiskCoordinates a scale 0 ι I G β b
      DifferentiableAt ℝ X a ∧ b a = Real.sqrt (B (X a) ⬝ᵥ B (X a)) ∧
        fderiv ℝ X a c.direction = c.T • B (X a) := by
  have hNonneg (a : Vec3 ℝ) : 0 ≤ diskPsi scale a := by
    unfold diskPsi
    have := hDisk.positiveScale
    positivity
  have hAt (φ : ℝ) :
      let a := transverseSlice φ 0
      let c := evaluateDiskCoordinates a scale 0 ι I G β b
      DifferentiableAt ℝ X a ∧ b a = Real.sqrt (B (X a) ⬝ᵥ B (X a)) ∧
        fderiv ℝ X a c.direction = c.T • B (X a) := by
    intro a c
    let slice := transverseSlice φ
    let ψ := diskPsi scale ∘ slice
    let v (u : Transverse) : Vec3 ℝ := ![-(ι (ψ u))*u 1,ι (ψ u)*u 0,1]
    let F := B ∘ X ∘ slice
    let D := fderiv ℝ X ∘ slice
    let S := fun u => F u ⬝ᵥ F u
    have hAxis : ContDiffAt ℝ 1 X a := by
      simpa [a,transverseSlice_coordinates] using hDisk.axisChart φ
    have hField : ContinuousAt B (X a) := by
      simpa [a,transverseSlice_coordinates] using hDisk.axisField φ
    have hSlice : ContinuousAt slice 0 :=
      transverseInclusion.continuous.continuousAt.add continuousAt_const
    have hΨ : ContinuousAt ψ 0 :=
      (contDiff_diskPsi scale).continuous.continuousAt.comp hSlice
    have hψ₀ : ψ 0 = 0 := by simp [ψ,slice,diskPsi,transverseSlice_coordinates]
    have hDomain : ∀ᶠ u in 𝓝 (0 : Transverse), ψ u < L :=
      hΨ.eventually (gt_mem_nhds (hψ₀.symm ▸ hL))
    have hIn : Tendsto ψ (𝓝 (0 : Transverse)) (𝓝[Icc 0 L] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hψ₀ ▸ hΨ.tendsto,hDomain.mono (fun u hu => ⟨hNonneg (slice u),hu.le⟩)⟩
    have hPitch : ContinuousAt (fun u => ι (ψ u)) 0 := by
      change Tendsto (ι ∘ ψ) (𝓝 0) (𝓝 (ι (ψ 0)))
      rw [hψ₀]
      exact hι.tendsto.comp hIn
    have hv : ContinuousAt v 0 := by
      apply continuousAt_pi.mpr
      intro i
      fin_cases i
      · exact hPitch.neg.mul (continuous_apply 1).continuousAt
      · exact hPitch.mul (continuous_apply 0).continuousAt
      · exact continuousAt_const
    have hF : ContinuousAt F 0 :=
      ContinuousAt.comp (f := X ∘ slice) hField (hAxis.continuousAt.comp hSlice)
    have hD : ContinuousAt D 0 := (hAxis.continuousAt_fderiv (by norm_num)).comp hSlice
    have hS : ContinuousAt S 0 := by
      have h := continuousAt_pi.mp hF
      have hs := (((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2))
      change ContinuousAt (fun u => F u 0 * F u 0 + F u 1 * F u 1 + F u 2 * F u 2) 0 at hs
      simpa only [S,dotProduct,Fin.sum_univ_three] using hs
    have hNZ : S 0 ≠ 0 := mt dotProduct_self_eq_zero.mp (hB₀ φ)
    have hNear : ∀ᶠ u in 𝓝[≠] (0 : Transverse), ψ u ∈ Ioo 0 L := by
      filter_upwards [hDomain.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hu₀
      refine ⟨?_,hu⟩
      have hp : 0 < u 0^2 + u 1^2 := by
        refine lt_of_le_of_ne (by positivity) ?_
        intro he
        have h₀ : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
        have h₁ : u 1 = 0 := by nlinarith [sq_nonneg (u 0)]
        exact hu₀ (by ext i; fin_cases i <;> assumption)
      have hs := hDisk.positiveScale
      have he : ψ u = scale * (u 0^2 + u 1^2)/2 := by
        simp [ψ,slice,Function.comp_apply,diskPsi,transverseSlice_coordinates]
      rw [he]
      positivity
    have hBActual : (b ∘ slice) =ᶠ[𝓝[≠] (0 : Transverse)] fun u => Real.sqrt (S u) :=
      hNear.mono (fun u hu => (hPunctured (slice u) hu).1)
    have hBAt : b a = Real.sqrt (B (X a) ⬝ᵥ B (X a)) :=
      tendsto_nhds_unique_of_eventuallyEq
        (((hb₀ φ).comp hSlice).continuousWithinAt.tendsto)
        ((Real.continuous_sqrt.continuousAt.comp hS).continuousWithinAt.tendsto) hBActual
    have hExact : (fun u => D u (v u)) =ᶠ[𝓝[≠] (0 : Transverse)] fun u => (G 0 / S u) • F u := by
      filter_upwards [hNear] with u hu
      obtain ⟨hb,hd⟩ := hPunctured (slice u) hu
      rw [diskCoordinateScale_eq_of_currentFree hL hDisk ⟨hu.1.le,hu.2.le⟩ hb] at hd
      simpa [D,v,ψ,slice,S,F,evaluateDiskCoordinates,DiskCoordinates.direction,
        transverseSlice_coordinates] using hd
    have hLimit : fderiv ℝ X a (v 0) = (G 0 / S 0) • F 0 :=
      tendsto_nhds_unique_of_eventuallyEq
        ((hD.clm_apply hv).continuousWithinAt.tendsto)
        (((continuousAt_const.div hS hNZ).smul hF).continuousWithinAt.tendsto) hExact
    have hcDir : c.direction = v 0 := by
      simp [c,v,a,ψ,slice,evaluateDiskCoordinates,DiskCoordinates.direction,transverseSlice_coordinates]
    have hcT : c.T = G 0 / S 0 :=
      diskCoordinateScale_eq_of_currentFree hL hDisk
        (show ψ 0 ∈ Icc 0 L by rw [hψ₀]; exact ⟨le_rfl,hL.le⟩) hBAt
    exact ⟨hAxis.differentiableAt (by norm_num),hBAt,by rw [hcDir,hcT]; exact hLimit⟩
  intro a ha
  by_cases hPos : 0 < diskPsi scale a
  · have h : diskPsi scale a ∈ Ioo 0 L := ⟨hPos,ha⟩
    exact ⟨(hDisk.diskGeometry a h).2.1.differentiableAt (by norm_num),hPunctured a h⟩
  · have hq : a 0^2+a 1^2 = 0 := by
      by_contra hq
      have hp := lt_of_le_of_ne (show 0 ≤ a 0^2+a 1^2 by positivity) (Ne.symm hq)
      have hs := hDisk.positiveScale
      apply hPos
      unfold diskPsi
      positivity
    have h₀ : a 0 = 0 := by nlinarith [sq_nonneg (a 1)]
    have h₁ : a 1 = 0 := by nlinarith [sq_nonneg (a 0)]
    have he : transverseSlice (a 2) 0 = a := by
      ext i
      fin_cases i <;> simp [transverseSlice_coordinates,h₀,h₁]
    exact he ▸ hAt (a 2)

/-- The punctured contravariant equations therefore supply the direction
hypothesis of the original vacuum family throughout its regular disk. -/
theorem currentFreeBoozerFamily_direction_of_punctured
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {I G ι : ℝ × ℝ → ℝ} {β b : ℝ × Vec3 ℝ → ℝ}
    {scale : ℝ → ℝ} {δ₀ L : ℝ}
    (hL : 0 < L)
    (hDisk : ∀ᶠ δ in 𝓝 δ₀, CurrentFreeBoozerDiskAt (fun q => B (δ,q)) (fun a => X (δ,a))
      (fun ψ => I (δ,ψ)) (fun ψ => G (δ,ψ)) (fun a => β (δ,a)) (scale δ) L)
    (hι : ∀ᶠ δ in 𝓝 δ₀, ContinuousWithinAt (fun ψ => ι (δ,ψ)) (Icc 0 L) 0)
    (hB₀ : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ, B (δ,X (δ,transverseSlice φ 0)) ≠ 0)
    (hb₀ : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ, ContinuousAt (fun a => b (δ,a)) (transverseSlice φ 0))
    (hPunctured : ∀ᶠ δ in 𝓝 δ₀, ∀ a : Vec3 ℝ, diskPsi (scale δ) a ∈ Ioo 0 L →
      let c := evaluateDiskCoordinates a (scale δ) 0 (fun ψ => ι (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun a => β (δ,a)) (fun a => b (δ,a))
      b (δ,a) = Real.sqrt (B (δ,X (δ,a)) ⬝ᵥ B (δ,X (δ,a))) ∧
        fderiv ℝ (fun p => X (δ,p)) a c.direction = c.T • B (δ,X (δ,a))) :
    ∀ᶠ δ in 𝓝 δ₀, ∀ a : Vec3 ℝ, diskPsi (scale δ) a < L →
      let c := evaluateDiskCoordinates a (scale δ) 0 (fun ψ => ι (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun a => β (δ,a)) (fun a => b (δ,a))
      DifferentiableAt ℝ (fun p => X (δ,p)) a ∧
      b (δ,a) = Real.sqrt (B (δ,X (δ,a)) ⬝ᵥ B (δ,X (δ,a))) ∧
      fderiv ℝ (fun p => X (δ,p)) a c.direction = c.T • B (δ,X (δ,a)) := by
  filter_upwards [hDisk,hι,hB₀,hb₀,hPunctured] with δ hd hi hB hb hP
  exact hd.direction_of_punctured hL hi hB hb hP

end GarrenBoozer.Vacuum
