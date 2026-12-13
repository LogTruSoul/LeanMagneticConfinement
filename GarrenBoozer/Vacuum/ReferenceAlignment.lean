import GarrenBoozer.Vacuum.ToroidalReferencePitch
import GarrenBoozer.Vacuum.ReferenceCrossSection

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

noncomputable def referenceCrossSectionPosition (chart : Transverse × ℝ → Vec3 ℝ)
    (w : Transverse) : Transverse :=
  ![Real.sqrt ((chart (w,0) 0)^2+(chart (w,0) 1)^2)-1,chart (w,0) 2]

/-- The full reference normalization data, including the shift in the old
labels and both equations for the inverse transverse relabeling. -/
structure AlignedReferenceLabels (chart : Transverse × ℝ → Vec3 ℝ) (w₀ : Transverse)
    (relabel : Transverse → Transverse) (phase : Transverse → ℝ) : Prop where
  referenceLabel : relabel (referenceCrossSectionPosition chart w₀) = w₀
  relabelRegular : ContDiffAt ℝ 4 relabel (referenceCrossSectionPosition chart w₀)
  phaseRegular : ContDiffAt ℝ 4 phase w₀
  coordinateRight : ∀ᶠ w in 𝓝 (referenceCrossSectionPosition chart w₀),
    referenceCrossSectionPosition chart (relabel w) = w
  coordinateLeft : ∀ᶠ w in 𝓝 w₀, relabel (referenceCrossSectionPosition chart w) = w
  referenceOrbit : ∀ᶠ w in 𝓝 w₀, ∀ t,
    chart (w,t) = (1+referenceCrossSectionPosition chart w 0) • circleRadial (t+phase w) +
      referenceCrossSectionPosition chart w 1 • basisPhi
  referenceAligned : ∀ᶠ w in 𝓝 (referenceCrossSectionPosition chart w₀), ∀ t : ℝ,
    chart (relabel w,t-phase (relabel w)) = centeredCylindricalChart (transverseSlice t w)

/-- At zero relative pitch, the pure toroidal reference chart can be
aligned to the normalized cylindrical reference by a spatial `C⁴` change
of transverse labels and a transverse shift of the toroidal coordinate.
The identity holds simultaneously for every angular coordinate. -/
theorem alignedReferenceLabels_of_pureToroidalReferenceChart {chart : Transverse × ℝ → Vec3 ℝ}
    {w₀ : Transverse} {s : Set Transverse} (hs : IsOpen s) (hw₀ : w₀ ∈ s)
    (hC : ContDiffAt ℝ 4 chart (w₀,0)) (hInv : (fderiv ℝ chart (w₀,0)).IsInvertible)
    (hPositive : 0 < chart (w₀,0) 0)
    (hToroidal : ∀ w ∈ s, ∀ t : ℝ,
      HasDerivAt (fun θ => chart (w,θ)) ![-chart (w,t) 1,chart (w,t) 0,0] t) :
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ,
      AlignedReferenceLabels chart w₀ relabel phase := by
  let q₀ := fun w => chart (w,0)
  let r := fun w => Real.sqrt ((q₀ w 0)^2+(q₀ w 1)^2)
  let z := fun w => q₀ w 2
  let phase := fun w => Real.arctan (q₀ w 1 / q₀ w 0)
  let coordinates := fun w : Transverse => (![r w-1,z w] : Transverse)
  have hQ : ContDiffAt ℝ 4 q₀ w₀ := hC.comp w₀ (by fun_prop)
  have hComp (i : Fin 3) := contDiffAt_pi.mp hQ i
  have hR : ContDiffAt ℝ 4 r w₀ := ((hComp 0).pow 2 |>.add ((hComp 1).pow 2)).sqrt (by
    have hPos : 0 < q₀ w₀ 0 := hPositive
    positivity)
  have hZ : ContDiffAt ℝ 4 z w₀ := hComp 2
  have hPhase : ContDiffAt ℝ 4 phase w₀ := ((hComp 1).div (hComp 0) hPositive.ne').arctan
  have hNearPositive : ∀ᶠ w in 𝓝 w₀, 0 < q₀ w 0 :=
    (hComp 0).continuousAt.eventually (Ioi_mem_nhds hPositive)
  have hOrbit : ∀ᶠ w in 𝓝 w₀, ∀ t, chart (w,t) = r w • circleRadial (t+phase w) + z w • basisPhi := by
    filter_upwards [hNearPositive,show ∀ᶠ w in 𝓝 w₀, w ∈ s from hs.mem_nhds hw₀] with w hp hw t
    have hRef := cartesian_eq_angularFrame (q := q₀ w) (t := 0) (by simpa [radialInFrame] using hp)
    dsimp only at hRef
    have hInitial : q₀ w = r w • circleRadial (phase w) + z w • basisPhi := by
      simpa [r,z,phase,radialInFrame,tangentialInFrame] using hRef.symm
    have hx := congrArg (fun p : Vec3 ℝ => p 0) hInitial
    have hy := congrArg (fun p : Vec3 ℝ => p 1) hInitial
    have hx' : q₀ w 0 = r w * Real.cos (phase w) := by simpa [circleRadial,basisPhi] using hx
    have hy' : q₀ w 1 = r w * Real.sin (phase w) := by simpa [circleRadial,basisPhi] using hy
    rw [pureToroidalReferenceLine_rotation (hToroidal w hw) t]
    change ![Real.cos t * q₀ w 0 - Real.sin t * q₀ w 1,
      Real.sin t * q₀ w 0 + Real.cos t * q₀ w 1,q₀ w 2] = _
    rw [hx',hy']
    ext i
    fin_cases i <;> simp [circleRadial,basisPhi,z,Real.cos_add,Real.sin_add] <;> ring
  let R := fun p : Transverse × ℝ => r p.1
  let Z := fun p : Transverse × ℝ => z p.1
  let angle := fun p : Transverse × ℝ => p.2 + phase p.1
  have hFst : ContDiffAt ℝ 4 (fun p : Transverse × ℝ => p.1) (w₀,angle (w₀,0)) :=
    contDiff_fst.contDiffAt
  have hR' : ContDiffAt ℝ 4 R (w₀,angle (w₀,0)) :=
    ContDiffAt.comp (g := r) (f := Prod.fst) _ hR hFst
  have hZ' : ContDiffAt ℝ 4 Z (w₀,angle (w₀,0)) :=
    ContDiffAt.comp (g := z) (f := Prod.fst) _ hZ hFst
  have hA : DifferentiableAt ℝ angle (w₀,0) :=
    (contDiff_snd.contDiffAt.add (hPhase.comp (w₀,0) contDiff_fst.contDiffAt)).differentiableAt
      (by norm_num : (4 : WithTop ℕ∞) ≠ 0)
  have hAN : fderiv ℝ angle (w₀,0) (0,1) ≠ 0 := by
    have hSlice : HasDerivAt (fun s : ℝ => (w₀,s)) ((0 : Transverse),(1 : ℝ)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) w₀).prodMk (hasDerivAt_id (0 : ℝ))
    have h := (hA.hasFDerivAt.comp_hasDerivAt 0 hSlice).deriv
    rw [← h]
    change deriv (fun s : ℝ => s+phase w₀) 0 ≠ 0
    have hDer : deriv (fun s : ℝ => s+phase w₀) 0 = 1 :=
      ((hasDerivAt_id (0 : ℝ)).add_const (phase w₀)).deriv
    rw [hDer]
    norm_num
  have hPos : chart =ᶠ[𝓝 (w₀,0)] fun p => R (p.1,angle p) • circleRadial (angle p) +
      Z (p.1,angle p) • basisPhi :=
    ((continuous_fst.continuousAt (x := (w₀,(0 : ℝ)))).tendsto.eventually hOrbit).mono
      (fun p hp => hp p.2)
  obtain ⟨relabel,hRef,hRelabel,hRight,hLeft⟩ := local_referenceCrossSection_relabeling
    (hC.differentiableAt (by norm_num)) hInv hA hAN hR' hZ' hPos
  change relabel (coordinates w₀) = w₀ at hRef
  change ContDiffAt ℝ 4 relabel (coordinates w₀) at hRelabel
  change ∀ᶠ w in 𝓝 (coordinates w₀), coordinates (relabel w) = w at hRight
  have hOrbit'₀ : ∀ᶠ w in 𝓝 w₀, ∀ t,
      chart (w,t) = (1+referenceCrossSectionPosition chart w 0) • circleRadial (t+phase w) +
        referenceCrossSectionPosition chart w 1 • basisPhi := by
    filter_upwards [hOrbit] with w hw t
    have hradius : 1 + referenceCrossSectionPosition chart w 0 = r w := by
      change 1 + (r w-1) = r w
      ring
    rw [hradius]
    exact hw t
  refine ⟨relabel,phase,hRef,hRelabel,hPhase,hRight,hLeft,hOrbit'₀,?_⟩
  have hOrbit' : ∀ᶠ w in 𝓝 (coordinates w₀), ∀ t,
      chart (relabel w,t) = r (relabel w) • circleRadial (t+phase (relabel w)) + z (relabel w) • basisPhi := by
    have hT : Tendsto relabel (𝓝 (coordinates w₀)) (𝓝 w₀) := by
      simpa only [hRef] using hRelabel.continuousAt.tendsto
    exact hT.eventually hOrbit
  filter_upwards [hOrbit',hRight] with w hw hSection t
  change coordinates (relabel w) = w at hSection
  have hRadius : r (relabel w) = 1 + w 0 := by
    have h := congrArg (fun p : Transverse => p 0) hSection
    change r (relabel w)-1 = w 0 at h
    linarith
  have hHeight : z (relabel w) = w 1 := congrArg (fun p : Transverse => p 1) hSection
  change chart (relabel w,t-phase (relabel w)) = _
  rw [hw,hRadius,hHeight,sub_add_cancel,transverseSlice_coordinates]
  ext i
  fin_cases i <;> simp [centeredCylindricalChart,circleRadial,basisPhi]

/-- Existence form of the normalized reference geometry. -/
theorem align_pureToroidalReferenceChart {chart : Transverse × ℝ → Vec3 ℝ}
    {w₀ : Transverse} {s : Set Transverse} (hs : IsOpen s) (hw₀ : w₀ ∈ s)
    (hC : ContDiffAt ℝ 4 chart (w₀,0)) (hInv : (fderiv ℝ chart (w₀,0)).IsInvertible)
    (hPositive : 0 < chart (w₀,0) 0)
    (hToroidal : ∀ w ∈ s, ∀ t : ℝ,
      HasDerivAt (fun θ => chart (w,θ)) ![-chart (w,t) 1,chart (w,t) 0,0] t) :
    ∃ wRef : Transverse, ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ,
      relabel wRef = w₀ ∧ ContDiffAt ℝ 4 relabel wRef ∧ ContDiffAt ℝ 4 phase wRef ∧
      ∀ᶠ w in 𝓝 wRef, ∀ t : ℝ,
        chart (relabel w,t-phase w) = centeredCylindricalChart (transverseSlice t w) := by
  obtain ⟨relabel,phase,h⟩ := alignedReferenceLabels_of_pureToroidalReferenceChart
    hs hw₀ hC hInv hPositive hToroidal
  have hShift : ContDiffAt ℝ 4 phase (relabel (referenceCrossSectionPosition chart w₀)) := by
    rw [h.referenceLabel]
    exact h.phaseRegular
  exact ⟨referenceCrossSectionPosition chart w₀,relabel,phase ∘ relabel,h.referenceLabel,
    h.relabelRegular,hShift.comp _ h.relabelRegular,h.referenceAligned⟩

/-- A spatial relabeling chosen from the reference chart does not consume
any family derivatives. Its chart variation is the old variation composed
with the same spatial map. -/
theorem familyVariation_spatial_relabeling {E F V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : ℝ × F → V} {relabel : E → F} {p : E}
    (hX : DifferentiableAt ℝ X (0,relabel p)) (hRelabel : DifferentiableAt ℝ relabel p) :
    familyVariation (fun w : ℝ × E => X (w.1,relabel w.2)) p = familyVariation X (relabel p) := by
  have hR : DifferentiableAt ℝ (fun w : ℝ × E => (w.1,relabel w.2)) (0,p) :=
    differentiableAt_fst.prodMk (hRelabel.comp (0,p) differentiableAt_snd)
  have hComp : DifferentiableAt ℝ (fun w : ℝ × E => X (w.1,relabel w.2)) (0,p) := hX.comp (0,p) hR
  exact (hasDerivAt_familyVariation hComp).unique (hasDerivAt_familyVariation hX)

/-- The reference geometric phase has zero derivative along any poloidal
direction annihilated by the normalized vacuum covector. -/
theorem referencePhase_poloidalDerivative_zero {chart : Transverse × ℝ → Vec3 ℝ}
    {R Z : Transverse × ℝ → ℝ} {phase : Transverse → ℝ} {a : Transverse × ℝ} {v : Transverse}
    (hC : DifferentiableAt ℝ chart a) (hPhase : DifferentiableAt ℝ phase a.1)
    (hR : DifferentiableAt ℝ R (a.1,a.2+phase a.1))
    (hZ : DifferentiableAt ℝ Z (a.1,a.2+phase a.1))
    (hPosition : chart =ᶠ[𝓝 a] fun p => R (p.1,p.2+phase p.1) • circleRadial (p.2+phase p.1) +
      Z (p.1,p.2+phase p.1) • basisPhi)
    (hRadius : R (a.1,a.2+phase a.1) ≠ 0)
    (hCovector : fderiv ℝ chart a (v,0) ⬝ᵥ
      (R (a.1,a.2+phase a.1))⁻¹ • circleTangent (a.2+phase a.1) = 0) :
    fderiv ℝ phase a.1 v = 0 := by
  let φ : Transverse × ℝ → ℝ := fun p => p.2 + phase p.1
  let P := ContinuousLinearMap.fst ℝ Transverse ℝ
  let Q := ContinuousLinearMap.snd ℝ Transverse ℝ
  have hA : HasFDerivAt φ (Q + (fderiv ℝ phase a.1).comp P) a :=
    Q.hasFDerivAt.add (hPhase.hasFDerivAt.comp a P.hasFDerivAt)
  have hZero := angularDerivative_of_normalizedVacuumGauge (ξ := (v,0)) hC hA.differentiableAt
    hR hZ hPosition hRadius hCovector
  rw [hA.fderiv] at hZero
  change 0 + fderiv ℝ phase a.1 v = 0 at hZero
  rwa [zero_add] at hZero

/-- The exact contravariant direction is preserved under a fixed transverse
relabeling and a toroidal shift with zero poloidal derivative. -/
theorem contravariantDirection_spatial_relabeling {chart : Transverse × ℝ → Vec3 ℝ}
    {relabel : Transverse → Transverse} {shift : Transverse → ℝ}
    {w v v₀ : Transverse} {t pitch T : ℝ} {B : Vec3 ℝ}
    (hRelabel : DifferentiableAt ℝ relabel w) (hShift : DifferentiableAt ℝ shift (relabel w))
    (hChart : DifferentiableAt ℝ chart (relabel w,t-shift (relabel w)))
    (hV : fderiv ℝ relabel w v = v₀) (hPhase : fderiv ℝ shift (relabel w) v₀ = 0)
    (hDirection : fderiv ℝ chart (relabel w,t-shift (relabel w)) (pitch • v₀,1) = T • B) :
    fderiv ℝ (fun p : Transverse × ℝ => chart (relabel p.1,p.2-shift (relabel p.1)))
      (w,t) (pitch • v,1) = T • B := by
  let P := ContinuousLinearMap.fst ℝ Transverse ℝ
  let Q := ContinuousLinearMap.snd ℝ Transverse ℝ
  have hU := hRelabel.hasFDerivAt.comp (w,t) P.hasFDerivAt
  have hφ := Q.hasFDerivAt.sub (hShift.hasFDerivAt.comp (w,t) hU)
  have hMap := hU.prodMk hφ
  have hDeriv := (hChart.hasFDerivAt.comp (w,t) hMap).fderiv
  change fderiv ℝ (fun p : Transverse × ℝ => chart (relabel p.1,p.2-shift (relabel p.1)))
    (w,t) = _ at hDeriv
  rw [hDeriv]
  change fderiv ℝ chart (relabel w,t-shift (relabel w))
    (fderiv ℝ relabel w (pitch • v),1 - fderiv ℝ shift (relabel w) (fderiv ℝ relabel w (pitch • v))) = _
  rw [map_smul,hV,map_smul,hPhase,smul_zero,sub_zero,hDirection]

end GarrenBoozer.Vacuum
