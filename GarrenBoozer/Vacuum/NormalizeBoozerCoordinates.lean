import GarrenBoozer.Vacuum.ReferenceAlignment
import GarrenBoozer.Vacuum.CanonicalBoozerGeometry
import GarrenBoozer.NearAxis.RadialPitch

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

/-- The parameter-independent change from normalized reference labels to
the original Boozer chart. -/
noncomputable def spatialBoozerRelabel (relabel : Transverse → Transverse)
    (phase : Transverse → ℝ) (a : Vec3 ℝ) : Vec3 ℝ :=
  let w := relabel (referenceDiskProjection a)
  transverseSlice (a 2 - phase w) w

/-- The same Cartesian family in the reference-normalized label system. -/
noncomputable def spatiallyRelabeledBoozerChart (X : ℝ × Vec3 ℝ → Vec3 ℝ)
    (relabel : Transverse → Transverse) (phase : Transverse → ℝ) (p : ℝ × Vec3 ℝ) : Vec3 ℝ :=
  X (p.1,spatialBoozerRelabel relabel phase p.2)

@[simp] theorem transverseSlice_phi (t : ℝ) (w : Transverse) : transverseSlice t w 2 = t := by
  rw [transverseSlice_coordinates]
  rfl

@[simp] theorem spatialBoozerRelabel_slice (relabel : Transverse → Transverse)
    (phase : Transverse → ℝ) (t : ℝ) (w : Transverse) :
    spatialBoozerRelabel relabel phase (transverseSlice t w) =
      transverseSlice (t-phase (relabel w)) (relabel w) := by
  simp [spatialBoozerRelabel,referenceDiskProjection_slice]

@[simp] theorem spatialBoozerRelabel_projection (relabel : Transverse → Transverse)
    (phase : Transverse → ℝ) (a : Vec3 ℝ) :
    referenceDiskProjection (spatialBoozerRelabel relabel phase a) = relabel (referenceDiskProjection a) := by
  simp [spatialBoozerRelabel,referenceDiskProjection_slice]

theorem referenceCrossSectionPosition_at_axis {chart : Transverse × ℝ → Vec3 ℝ}
    (hAxis : chart (0,0) = ![1,0,0]) : referenceCrossSectionPosition chart 0 = 0 := by
  rw [referenceCrossSectionPosition,hAxis]
  ext i
  fin_cases i <;> norm_num

theorem referenceCrossSectionPosition_contDiffAt {chart : Transverse × ℝ → Vec3 ℝ}
    {w : Transverse} (hChart : ContDiffAt ℝ 4 chart (w,0))
    (hPositive : 0 < chart (w,0) 0) : ContDiffAt ℝ 4 (referenceCrossSectionPosition chart) w := by
  have hTrace : ContDiffAt ℝ 4 (fun p : Transverse => chart (p,(0 : ℝ))) w := hChart.comp w (by fun_prop)
  have h (i : Fin 3) := contDiffAt_pi.mp hTrace i
  have hNonzero : (chart (w,0) 0)^2+(chart (w,0) 1)^2 ≠ 0 := by positivity
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact (((h 0).pow 2).add ((h 1).pow 2)).sqrt hNonzero |>.sub contDiffAt_const
  · exact h 2

theorem spatialBoozerRelabel_phi (relabel : Transverse → Transverse)
    (phase : Transverse → ℝ) (a : Vec3 ℝ) :
    spatialBoozerRelabel relabel phase a 2 = shiftedToroidalLabel (fun w => -phase (relabel w)) a := by
  simp [spatialBoozerRelabel,shiftedToroidalLabel,sub_eq_add_neg]

/-- A relabeling changes only the origin along each periodic toroidal trace. -/
theorem spatiallyRelabeledBoozerChart_periodic {X : ℝ × Vec3 ℝ → Vec3 ℝ}
    (relabel : Transverse → Transverse) (phase : Transverse → ℝ)
    (h : ∀ p : ℝ × Transverse, Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (p : ℝ × Transverse) :
    Function.Periodic (fun t => pairedBoozerChart (spatiallyRelabeledBoozerChart X relabel phase) (p,t))
      (2*Real.pi) := by
  intro t
  simp only [pairedBoozerChart,spatiallyRelabeledBoozerChart,spatialBoozerRelabel_slice]
  rw [show t+2*Real.pi-phase (relabel p.2) = t-phase (relabel p.2)+2*Real.pi by ring]
  exact h (p.1,relabel p.2) (t-phase (relabel p.2))

private theorem transverseSlice_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : Transverse × ℝ => transverseSlice p.2 p.1) := by
  rw [contDiff_pi]
  intro i
  simp only [transverseSlice_coordinates]
  fin_cases i
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.comp contDiff_fst
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.comp contDiff_fst
  · exact contDiff_snd

/-- A `Cⁿ` transverse relabeling and reference phase have `Cⁿ` spatial
regularity when lifted to the full three-dimensional disk chart. -/
theorem spatialBoozerRelabel_contDiffAt {n : WithTop ℕ∞} {a : Vec3 ℝ}
    {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    (hR : ContDiffAt ℝ n relabel (referenceDiskProjection a))
    (hP : ContDiffAt ℝ n phase (relabel (referenceDiskProjection a))) :
    ContDiffAt ℝ n (spatialBoozerRelabel relabel phase) a := by
  let W := relabel ∘ referenceDiskProjection
  let T := fun p : Vec3 ℝ => p 2 - phase (W p)
  have hW : ContDiffAt ℝ n W a := hR.comp a referenceDiskProjection.contDiff.contDiffAt
  have hT : ContDiffAt ℝ n T a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.sub (hP.comp a hW)
  exact transverseSlice_contDiff.contDiffAt.comp a (hW.prodMk hT)

/-- The reference spatial relabeling does not lower the regularity of the
family variation when its own derivatives have the same order. -/
theorem spatiallyRelabeledBoozerChart_variation {X : ℝ × Vec3 ℝ → Vec3 ℝ}
    {relabel : Transverse → Transverse} {phase : Transverse → ℝ} {a : Vec3 ℝ}
    (hX : ContDiffAt ℝ 2 X (0,spatialBoozerRelabel relabel phase a))
    (hR : ContDiffAt ℝ 4 relabel (referenceDiskProjection a))
    (hP : ContDiffAt ℝ 4 phase (relabel (referenceDiskProjection a)))
    (hV : ContDiffAt ℝ 4 (familyVariation X) (spatialBoozerRelabel relabel phase a)) :
    ContDiffAt ℝ 4 (familyVariation (spatiallyRelabeledBoozerChart X relabel phase)) a := by
  have hRelabel := spatialBoozerRelabel_contDiffAt hR hP
  have hCompound := hV.comp a hRelabel
  have hXNear : ∀ᶠ p in 𝓝 a, DifferentiableAt ℝ X (0,spatialBoozerRelabel relabel phase p) := by
    have hPair : ContinuousAt (fun p : Vec3 ℝ => ((0 : ℝ),spatialBoozerRelabel relabel phase p)) a :=
      continuousAt_const.prodMk hRelabel.continuousAt
    exact (hPair.tendsto.eventually (hX.eventually (by norm_num))).mono
      (fun _ h => h.differentiableAt (by norm_num))
  apply hCompound.congr_of_eventuallyEq
  filter_upwards [hXNear,hRelabel.eventually (by norm_num)] with p hp hrp
  exact familyVariation_spatial_relabeling hp (hrp.differentiableAt (by norm_num))

/-- The two vacuum covector terms pull back through an actual spatial
coordinate change by the Fréchet chain rule. -/
theorem vacuumCovector_precompose {B chart relabel : Vec3 ℝ → Vec3 ℝ}
    {ψ φ β : Vec3 ℝ → ℝ} {G : ℝ} {a v : Vec3 ℝ}
    (hRelabel : DifferentiableAt ℝ relabel a)
    (hChart : DifferentiableAt ℝ chart (relabel a))
    (hψ : DifferentiableAt ℝ ψ (relabel a)) (hφ : DifferentiableAt ℝ φ (relabel a))
    (hCov : ∀ u : Vec3 ℝ, B (chart (relabel a)) ⬝ᵥ fderiv ℝ chart (relabel a) u =
      β (relabel a) * fderiv ℝ ψ (relabel a) u + G * fderiv ℝ φ (relabel a) u) :
    B ((chart ∘ relabel) a) ⬝ᵥ fderiv ℝ (chart ∘ relabel) a v =
      (β ∘ relabel) a * fderiv ℝ (ψ ∘ relabel) a v + G * fderiv ℝ (φ ∘ relabel) a v := by
  rw [(hChart.hasFDerivAt.comp a hRelabel.hasFDerivAt).fderiv,
    (hψ.hasFDerivAt.comp a hRelabel.hasFDerivAt).fderiv,
    (hφ.hasFDerivAt.comp a hRelabel.hasFDerivAt).fderiv]
  exact hCov (fderiv ℝ relabel a v)

/-- The old radial flux and toroidal angle pull back to a transverse flux
shape and the shifted toroidal angle of the normalized chart. -/
theorem spatialBoozerRelabel_covariant
    {B chart : Vec3 ℝ → Vec3 ℝ} {a v : Vec3 ℝ}
    {relabel : Transverse → Transverse} {phase fluxShape : Transverse → ℝ}
    {β₀ G scale : ℝ}
    (hR : ContDiffAt ℝ 1 relabel (referenceDiskProjection a))
    (hP : ContDiffAt ℝ 1 phase (relabel (referenceDiskProjection a)))
    (hShape : DifferentiableAt ℝ fluxShape (relabel (referenceDiskProjection a)))
    (hChart : DifferentiableAt ℝ chart (spatialBoozerRelabel relabel phase a))
    (hCov : ∀ u : Vec3 ℝ,
      let b := spatialBoozerRelabel relabel phase a
      B (chart b) ⬝ᵥ fderiv ℝ chart b u =
        β₀ * fderiv ℝ (fun p => scale * fluxShape (referenceDiskProjection p)) b u + G * u 2) :
    let X := chart ∘ spatialBoozerRelabel relabel phase
    B (X a) ⬝ᵥ fderiv ℝ X a v =
      β₀ * fderiv ℝ (fun p => scale * fluxShape (relabel (referenceDiskProjection p))) a v +
        G * fderiv ℝ (shiftedToroidalLabel (fun w => -phase (relabel w))) a v := by
  let F := spatialBoozerRelabel relabel phase
  let ψ := fun p : Vec3 ℝ => scale * fluxShape (referenceDiskProjection p)
  let φ := fun p : Vec3 ℝ => p 2
  have hFlux : DifferentiableAt ℝ ψ (F a) := by
    have hShape' : DifferentiableAt ℝ fluxShape (referenceDiskProjection (F a)) := by
      simpa only [F,spatialBoozerRelabel_projection] using hShape
    exact (hShape'.comp (F a) referenceDiskProjection.differentiableAt).const_mul scale
  have hAngle : DifferentiableAt ℝ φ (F a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).differentiableAt
  have hφ (u : Vec3 ℝ) : fderiv ℝ φ (F a) u = u 2 :=
    congrArg (fun L : Vec3 ℝ →L[ℝ] ℝ => L u)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).fderiv
  have hOld (u : Vec3 ℝ) : B (chart (F a)) ⬝ᵥ fderiv ℝ chart (F a) u =
      β₀ * fderiv ℝ ψ (F a) u + G * fderiv ℝ φ (F a) u := by
    rw [hφ]
    exact hCov u
  have hNew := vacuumCovector_precompose (β := fun _ => β₀) (G := G) (v := v)
    ((spatialBoozerRelabel_contDiffAt hR hP).differentiableAt (by norm_num)) hChart hFlux hAngle hOld
  have hψEq : ψ ∘ F = fun p => scale * fluxShape (relabel (referenceDiskProjection p)) := by
    funext p
    simp only [Function.comp_apply,ψ,F,spatialBoozerRelabel_projection]
  have hφEq : φ ∘ F = shiftedToroidalLabel (fun w => -phase (relabel w)) :=
    funext (spatialBoozerRelabel_phi relabel phase)
  change B ((chart ∘ F) a) ⬝ᵥ fderiv ℝ (chart ∘ F) a v =
    β₀ * fderiv ℝ (fun p => scale * fluxShape (relabel (referenceDiskProjection p))) a v +
      G * fderiv ℝ (shiftedToroidalLabel (fun w => -phase (relabel w))) a v
  rw [← hψEq,← hφEq]
  exact hNew

set_option maxHeartbeats 700000 in
/-- A circular reference phase absorbs only the radial flux part of the
covector. It is therefore stationary along the original poloidal vector
wherever that vector annihilates the vacuum covector. -/
theorem AlignedReferenceLabels.phase_poloidal_zero
    {chart : Transverse × ℝ → Vec3 ℝ} {w₀ : Transverse}
    {relabel : Transverse → Transverse} {phase : Transverse → ℝ} {v : Transverse → Transverse}
    (h : AlignedReferenceLabels chart w₀ relabel phase)
    (hC : ContDiffAt ℝ 4 chart (w₀,0)) (hPositive : 0 < chart (w₀,0) 0)
    (hAnnihilate : ∀ᶠ w in 𝓝 w₀, fderiv ℝ chart (w,0) (v w,0) ⬝ᵥ
      cartesianToroidalReference (chart (w,0)) = 0) :
    ∀ᶠ w in 𝓝 w₀, fderiv ℝ phase w (v w) = 0 := by
  let q₀ := fun w => chart (w,0)
  let r := fun w => Real.sqrt ((q₀ w 0)^2+(q₀ w 1)^2)
  let z := fun w => q₀ w 2
  let R := fun p : Transverse × ℝ => r p.1
  let Z := fun p : Transverse × ℝ => z p.1
  have hQ : ContDiffAt ℝ 4 q₀ w₀ := hC.comp w₀ (by fun_prop)
  have hComp (i : Fin 3) := contDiffAt_pi.mp hQ i
  have hR : ContDiffAt ℝ 4 r w₀ := ((hComp 0).pow 2 |>.add ((hComp 1).pow 2)).sqrt (by
    have hPos : 0 < q₀ w₀ 0 := hPositive
    positivity)
  have hZ : ContDiffAt ℝ 4 z w₀ := hComp 2
  have hNearPositive : ∀ᶠ w in 𝓝 w₀, 0 < q₀ w 0 :=
    (hComp 0).continuousAt.eventually (Ioi_mem_nhds hPositive)
  have hNearChart : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ 4 chart (w,0) := by
    have hCont : ContinuousAt (fun w : Transverse => (w,(0 : ℝ))) w₀ := by fun_prop
    exact hCont.tendsto.eventually (hC.eventually (by norm_num))
  have hOrbit' : ∀ᶠ w in 𝓝 w₀, ∀ t,
      chart (w,t) = r w • circleRadial (t+phase w) + z w • basisPhi := by
    filter_upwards [h.referenceOrbit] with w hw t
    have hr : 1 + referenceCrossSectionPosition chart w 0 = r w := by
      change 1 + (r w-1) = r w
      ring
    rw [hr] at hw
    exact hw t
  filter_upwards [hAnnihilate,hNearPositive,hNearChart,h.phaseRegular.eventually (by norm_num),
    hR.eventually (by norm_num),hZ.eventually (by norm_num),hOrbit',eventually_eventually_nhds.2 hOrbit']
    with w hAnn hw hCw hPw hRw hZw hOrb hNearOrb
  have hPos (p : Transverse × ℝ) (hp : ∀ t : ℝ,
      chart (p.1,t) = r p.1 • circleRadial (t+phase p.1) + z p.1 • basisPhi) :
      chart p = R (p.1,p.2+phase p.1) • circleRadial (p.2+phase p.1) +
        Z (p.1,p.2+phase p.1) • basisPhi := hp p.2
  have hPosition : chart =ᶠ[𝓝 (w,0)] fun p => R (p.1,p.2+phase p.1) • circleRadial (p.2+phase p.1) +
      Z (p.1,p.2+phase p.1) • basisPhi :=
    ((continuous_fst.continuousAt (x := (w,(0 : ℝ)))).tendsto.eventually hNearOrb).mono hPos
  have hRpos : r w ≠ 0 := by
    have h : 0 < (q₀ w 0)^2+(q₀ w 1)^2 := by positivity
    exact (Real.sqrt_pos.2 h).ne'
  have hFieldEq : cartesianToroidalReference (chart (w,0)) = (r w)⁻¹ • circleTangent (0+phase w) := by
    rw [hOrb 0]
    exact cartesianToroidalReference_circular (R := fun _ => r w) (Z := fun _ => z w) (δ := 0) hRpos
  rw [hFieldEq] at hAnn
  have hR' : DifferentiableAt ℝ R (w,0+phase w) := DifferentiableAt.comp
    (f := Prod.fst) (g := r) (w,0+phase w) (hRw.differentiableAt (by norm_num)) differentiableAt_fst
  have hZ' : DifferentiableAt ℝ Z (w,0+phase w) := DifferentiableAt.comp
    (f := Prod.fst) (g := z) (w,0+phase w) (hZw.differentiableAt (by norm_num)) differentiableAt_fst
  exact referencePhase_poloidalDerivative_zero (chart := chart) (R := R) (Z := Z)
    (a := (w,0)) (phase := phase) (v := v w) (hCw.differentiableAt (by norm_num))
    (hPw.differentiableAt (by norm_num)) hR' hZ' hPosition hRpos hAnn

/-- The normalized transverse generator is the pushforward by the actual
cylindrical reference section. -/
noncomputable def relabeledPoloidalGenerator (chart : Transverse × ℝ → Vec3 ℝ)
    (relabel : Transverse → Transverse) (generator : Transverse → Transverse)
    (w : Transverse) : Transverse :=
  fderiv ℝ (referenceCrossSectionPosition chart) (relabel w) (generator (relabel w))

theorem AlignedReferenceLabels.generator_pushback
    {chart : Transverse × ℝ → Vec3 ℝ} {w₀ : Transverse}
    {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    (h : AlignedReferenceLabels chart w₀ relabel phase)
    (hSection : ContDiffAt ℝ 1 (referenceCrossSectionPosition chart) w₀)
    (generator : Transverse → Transverse) :
    ∀ᶠ w in 𝓝 (referenceCrossSectionPosition chart w₀),
      fderiv ℝ relabel w (relabeledPoloidalGenerator chart relabel generator w) = generator (relabel w) := by
  have hr : Tendsto relabel (𝓝 (referenceCrossSectionPosition chart w₀)) (𝓝 w₀) := by
    simpa only [h.referenceLabel] using h.relabelRegular.continuousAt.tendsto
  have hLeft : ∀ᶠ w in 𝓝 w₀, relabel ∘ referenceCrossSectionPosition chart =ᶠ[𝓝 w] id :=
    eventually_eventually_nhds.2 h.coordinateLeft
  filter_upwards [h.coordinateRight, h.relabelRegular.eventually (by norm_num),
    hr.eventually (hSection.eventually (by norm_num)), hr.eventually hLeft]
    with w hCoord hR hS hL
  have hDeriv := (hR.differentiableAt (by norm_num)).hasFDerivAt
  have hAt : HasFDerivAt relabel (fderiv ℝ relabel w)
      (referenceCrossSectionPosition chart (relabel w)) := by simpa only [hCoord] using hDeriv
  have hChain := hAt.comp (relabel w) (hS.differentiableAt (by norm_num)).hasFDerivAt
  have hDiff := (hChain.congr_of_eventuallyEq hL.symm).unique (hasFDerivAt_id (relabel w))
  exact congrArg (fun L : Transverse →L[ℝ] Transverse => L (generator (relabel w))) hDiff

theorem AlignedReferenceLabels.generator_zero
    {chart : Transverse × ℝ → Vec3 ℝ} {relabel : Transverse → Transverse}
    {phase : Transverse → ℝ} (h : AlignedReferenceLabels chart 0 relabel phase)
    (hCoord : referenceCrossSectionPosition chart 0 = 0) {generator : Transverse → Transverse}
    (hZero : generator 0 = 0) : relabeledPoloidalGenerator chart relabel generator 0 = 0 := by
  have hLabel : relabel 0 = 0 := by simpa only [hCoord] using h.referenceLabel
  simp [relabeledPoloidalGenerator,hLabel,hZero]

/-- The regular radial Boozer flux and lifted toroidal coordinate both
annihilate the original disk's poloidal generator in a fixed section. -/
theorem radialFlux_annihilates_poloidal (scale t : ℝ) (w : Transverse) :
    fderiv ℝ (diskPsi scale) (transverseSlice t w) (transverseSlice 0 (poloidalGenerator w)) = 0 := by
  have h0 : poloidalGenerator w 0 = -w 1 := by simp [poloidalGenerator,transverseBasis]
  have h1 : poloidalGenerator w 1 = w 0 := by simp [poloidalGenerator,transverseBasis]
  rw [fderiv_diskPsi]
  simp only [transverseSlice_coordinates,Matrix.cons_val_zero,Matrix.cons_val_one,h0,h1]
  ring

/-- The Boozer covariant vacuum form kills poloidal variations of the
old disk labels. This supplies the premise for the phase cancellation
used in the transformed contravariant direction. -/
theorem vacuumCovector_annihilates_poloidal
    {chart : Vec3 ℝ → Vec3 ℝ} {w : Transverse} {t scale beta G : ℝ}
    {B : Vec3 ℝ → Vec3 ℝ} (hChart : DifferentiableAt ℝ chart (transverseSlice t w))
    (hCov : ∀ v : Vec3 ℝ, B (chart (transverseSlice t w)) ⬝ᵥ
      fderiv ℝ chart (transverseSlice t w) v =
        beta * fderiv ℝ (diskPsi scale) (transverseSlice t w) v + G * v 2) :
    fderiv ℝ (fun p : Transverse × ℝ => chart (transverseSlice p.2 p.1))
      (w,t) (poloidalGenerator w,0) ⬝ᵥ B (chart (transverseSlice t w)) = 0 := by
  let L := (transverseInclusion.comp (ContinuousLinearMap.fst ℝ Transverse ℝ)) +
    (ContinuousLinearMap.snd ℝ Transverse ℝ).smulRight (basisPhi : Vec3 ℝ)
  have hF : HasFDerivAt (fun p : Transverse × ℝ => transverseSlice p.2 p.1) L (w,t) :=
    L.hasFDerivAt
  change fderiv ℝ (chart ∘ fun p : Transverse × ℝ => transverseSlice p.2 p.1)
    (w,t) (poloidalGenerator w,0) ⬝ᵥ B (chart (transverseSlice t w)) = 0
  rw [(hChart.hasFDerivAt.comp (w,t) hF).fderiv,
    ContinuousLinearMap.comp_apply, dotProduct_comm]
  change B (chart (transverseSlice t w)) ⬝ᵥ
    fderiv ℝ chart (transverseSlice t w) (transverseSlice 0 (poloidalGenerator w)) = 0
  rw [hCov,radialFlux_annihilates_poloidal]
  simp

/-- Exact off-axis contravariant equations survive reference normalization
on one transverse neighborhood and at every toroidal label. The pushed
generator uses the actual section derivative. -/
theorem AlignedReferenceLabels.exact_contravariant_relabeling
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {w₀ : Transverse}
    {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    {generator : Transverse → Transverse} {pitch : ℝ × Transverse → ℝ}
    {T : (ℝ × Transverse) × ℝ → ℝ}
    (h : AlignedReferenceLabels (fun p => X (0,transverseSlice p.2 p.1)) w₀ relabel phase)
    (hSection : ContDiffAt ℝ 1 (referenceCrossSectionPosition (fun p => X (0,transverseSlice p.2 p.1))) w₀)
    (hPhase : ∀ᶠ w in 𝓝 w₀, fderiv ℝ phase w (generator w) = 0)
    (hRegular : ∀ᶠ w in 𝓝 w₀, ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      DifferentiableAt ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1)) (w,p.2))
    (hContra : ∀ᶠ w in 𝓝 w₀, ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      fderiv ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1))
        (w,p.2) (pitch (p.1,w) • generator w,1) =
          T ((p.1,w),p.2) • B (p.1,X (p.1,transverseSlice p.2 w))) :
    let X' := spatiallyRelabeledBoozerChart X relabel phase
    let pitch' := fun p : ℝ × Transverse => pitch (p.1,relabel p.2)
    let T' := fun q : (ℝ × Transverse) × ℝ => T ((q.1.1,relabel q.1.2),q.2-phase (relabel q.1.2))
    let generator' := relabeledPoloidalGenerator (fun p => X (0,transverseSlice p.2 p.1)) relabel generator
    ∀ᶠ w in 𝓝 (referenceCrossSectionPosition (fun p => X (0,transverseSlice p.2 p.1)) w₀),
      ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
        fderiv ℝ (fun a : Transverse × ℝ => X' (p.1,transverseSlice a.2 a.1))
          (w,p.2) (pitch' (p.1,w) • generator' w,1) =
            T' ((p.1,w),p.2) • B (p.1,X' (p.1,transverseSlice p.2 w)) := by
  dsimp only
  have hr : Tendsto relabel
      (𝓝 (referenceCrossSectionPosition (fun p => X (0,transverseSlice p.2 p.1)) w₀)) (𝓝 w₀) := by
    simpa only [h.referenceLabel] using h.relabelRegular.continuousAt.tendsto
  filter_upwards [h.generator_pushback hSection generator, h.relabelRegular.eventually (by norm_num),
    hr.eventually (h.phaseRegular.eventually (by norm_num)), hr.eventually hPhase,
    hr.eventually hRegular, hr.eventually hContra] with w hGenerator hR hP hPhase hChart hOld t
  let translate := fun p : ℝ × ℝ => (p.1,p.2-phase (relabel w))
  have hTrace : Tendsto translate (𝓝 (0,t)) (𝓝 (0,t-phase (relabel w))) := by
    have hC : Continuous translate := by dsimp [translate]; fun_prop
    exact hC.continuousAt.tendsto
  filter_upwards [hTrace.eventually (hChart (t-phase (relabel w))),
    hTrace.eventually (hOld (t-phase (relabel w)))] with p hc ho
  simp only [spatiallyRelabeledBoozerChart,spatialBoozerRelabel_slice]
  exact contravariantDirection_spatial_relabeling (hR.differentiableAt (by norm_num))
    (hP.differentiableAt (by norm_num)) hc hGenerator hPhase ho

/-- Reference normalization for an arbitrary zero-pitch Cartesian Boozer
disk, retaining actual periodic geometry and the off-axis directional
equation. The old covariant form supplies the phase cancellation. -/
theorem normalize_zeroPitch_periodicCartesianBoozer {X B : ℝ × Vec3 ℝ → Vec3 ℝ}
    {s : Set Transverse} {pitch : ℝ × Transverse → ℝ} {T : (ℝ × Transverse) × ℝ → ℝ}
    {scale G : ℝ} {beta : Transverse → ℝ}
    (hs : IsOpen s) (h0 : (0 : Transverse) ∈ s)
    (hAxis : X (0,transverseSlice 0 0) = ![1,0,0])
    (hC : ContDiffAt ℝ 4 (fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)) (0,0))
    (hInv : (fderiv ℝ (fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)) (0,0)).IsInvertible)
    (hToroidal : ∀ w ∈ s, ∀ t : ℝ,
      HasDerivAt (fun θ => X (0,transverseSlice θ w))
        ![-X (0,transverseSlice t w) 1,X (0,transverseSlice t w) 0,0] t)
    (hRefCov : ∀ᶠ w in 𝓝 (0 : Transverse),
      DifferentiableAt ℝ (fun a => X (0,a)) (transverseSlice 0 w) ∧
      ∀ v : Vec3 ℝ, cartesianToroidalReference (X (0,transverseSlice 0 w)) ⬝ᵥ
        fderiv ℝ (fun a => X (0,a)) (transverseSlice 0 w) v =
          beta w * fderiv ℝ (diskPsi scale) (transverseSlice 0 w) v + G * v 2)
    (hRegular : ∀ w ∈ s, ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      DifferentiableAt ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1)) (w,p.2))
    (hContra : ∀ w ∈ s, ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      fderiv ℝ (fun a : Transverse × ℝ => X (p.1,transverseSlice a.2 a.1))
        (w,p.2) (pitch (p.1,w) • poloidalGenerator w,1) =
          T ((p.1,w),p.2) • B (p.1,X (p.1,transverseSlice p.2 w))) :
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ, ∃ s' : Set Transverse,
    let X' := spatiallyRelabeledBoozerChart X relabel phase
    let pitch' := fun p : ℝ × Transverse => pitch (p.1,relabel p.2)
    let T' := fun q : (ℝ × Transverse) × ℝ => T ((q.1.1,relabel q.1.2),q.2-phase (relabel q.1.2))
    let generator' := relabeledPoloidalGenerator (fun p => X (0,transverseSlice p.2 p.1)) relabel poloidalGenerator
    IsOpen s' ∧ (0 : Transverse) ∈ s' ∧ MapsTo relabel s' s ∧ relabel 0 = 0 ∧ generator' 0 = 0 ∧
      (∀ w ∈ s', ContDiffAt ℝ 4 relabel w ∧ ContDiffAt ℝ 4 phase (relabel w)) ∧
      (∀ w ∈ s', ∀ t : ℝ, X' (0,transverseSlice t w) = centeredCylindricalChart (transverseSlice t w)) ∧
      (∀ w ∈ s', ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
        fderiv ℝ (fun a : Transverse × ℝ => X' (p.1,transverseSlice a.2 a.1))
          (w,p.2) (pitch' (p.1,w) • generator' w,1) = T' ((p.1,w),p.2) • B (p.1,X' (p.1,transverseSlice p.2 w))) := by
  let chart := fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)
  have hAxis' : chart (0,0) = ![1,0,0] := hAxis
  have hPositive : 0 < chart (0,0) 0 := by rw [hAxis']; norm_num
  have hCoordinate := referenceCrossSectionPosition_at_axis hAxis'
  change referenceCrossSectionPosition (fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)) 0 = 0 at hCoordinate
  obtain ⟨relabel,phase,h⟩ := alignedReferenceLabels_of_pureToroidalReferenceChart
    hs h0 hC hInv hPositive hToroidal
  have hR0 : relabel 0 = 0 := by simpa only [hCoordinate] using h.referenceLabel
  have hR : ContDiffAt ℝ 4 relabel 0 := by simpa only [hCoordinate] using h.relabelRegular
  have hTendsto : Tendsto relabel (𝓝 0) (𝓝 0) := by simpa only [hR0] using hR.continuousAt.tendsto
  have hAnn : ∀ᶠ w in 𝓝 (0 : Transverse),
      fderiv ℝ chart (w,0) (poloidalGenerator w,0) ⬝ᵥ cartesianToroidalReference (chart (w,0)) = 0 := by
    filter_upwards [hRefCov] with w hw
    exact vacuumCovector_annihilates_poloidal hw.1 hw.2
  have hPhase := h.phase_poloidal_zero hC hPositive hAnn
  have hDom : ∀ᶠ w in 𝓝 (0 : Transverse), w ∈ s := hs.mem_nhds h0
  have hSection := (referenceCrossSectionPosition_contDiffAt hC hPositive).of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hNewContra := h.exact_contravariant_relabeling hSection hPhase
    (hDom.mono fun w hw => hRegular w hw) (hDom.mono fun w hw => hContra w hw)
  rw [hCoordinate] at hNewContra
  have hNewRef := h.referenceAligned
  rw [hCoordinate] at hNewRef
  have hNear := (hTendsto.eventually hDom).and
    ((hR.eventually (by norm_num)).and ((hTendsto.eventually (h.phaseRegular.eventually (by norm_num))).and
      (hNewRef.and hNewContra)))
  obtain ⟨s',hs'sub,hs',h0'⟩ := mem_nhds_iff.mp hNear
  refine ⟨relabel,phase,s',hs',h0',fun w hw => (hs'sub hw).1,hR0,
    h.generator_zero hCoordinate (by simp [poloidalGenerator]),?_,?_,?_⟩
  · exact fun w hw => ⟨(hs'sub hw).2.1,(hs'sub hw).2.2.1⟩
  · intro w hw t
    simpa only [spatiallyRelabeledBoozerChart,spatialBoozerRelabel_slice] using (hs'sub hw).2.2.2.1 t
  · exact fun w hw => (hs'sub hw).2.2.2.2

end GarrenBoozer.Vacuum
