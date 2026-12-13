import GarrenBoozer.Vacuum.NormalizeBoozerCoordinates

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

private theorem transverseSlice_reconstruct (a : Vec3 ℝ) :
    transverseSlice (a 2) (referenceDiskProjection a) = a := by
  ext i
  fin_cases i <;> simp [transverseSlice_coordinates,referenceDiskProjection]

private theorem centeredCylindricalChart_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n centeredCylindricalChart := by
  have h (i : Fin 3) : ContDiff ℝ n (fun a : Vec3 ℝ => a i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_const.add (h 0)).mul (h 2).cos
  · exact (contDiff_const.add (h 0)).mul (h 2).sin
  · exact h 1

/-- The exact ungauged form used by the vacuum proof follows from the old
covariant row and the spatial reference relabeling, with all first family
derivatives obtained by the chain rule. -/
theorem UngaugedVacuumFormData.of_reference_relabeling
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {s physicalRegion : Set _}
    {G fluxScale : ℝ → ℝ} {beta : ℝ × Transverse → ℝ}
    {relabel : Transverse → Transverse} {phase fluxShape : Transverse → ℝ}
    (hs : IsOpen s) (hPhysical : IsOpen physicalRegion)
    (hR : ∀ w ∈ s, ContDiffAt ℝ 4 relabel w ∧ ContDiffAt ℝ 4 phase (relabel w))
    (hAligned : ∀ w ∈ s, ∀ t : ℝ,
      X (0,transverseSlice (t-phase (relabel w)) (relabel w)) = centeredCylindricalChart (transverseSlice t w))
    (hMap : ∀ w ∈ s, ∀ t : ℝ, X (0,transverseSlice t (relabel w)) ∈ physicalRegion)
    (hVariation : ∀ w ∈ s, ∀ t : ℝ, ContDiffAt ℝ 4 (familyVariation X) (transverseSlice t (relabel w)))
    (hFieldReg : ContDiffOn ℝ 4 (fun q => B (0,q)) physicalRegion)
    (hJoint : ∀ w ∈ s, ∀ t : ℝ, ContDiffAt ℝ 2 X (0,transverseSlice t (relabel w)))
    (hFlux : ∀ w ∈ s, ContDiffAt ℝ 2 fluxShape (relabel w))
    (hBeta : ∀ w ∈ s, ContDiffAt ℝ 2 beta (0,relabel w))
    (hG : DifferentiableAt ℝ G 0) (hScale : DifferentiableAt ℝ fluxScale 0)
    (hCov : ∀ w ∈ s, ∀ t : ℝ, ∀ᶠ δ in 𝓝 0, ∀ v : Vec3 ℝ,
      let a := transverseSlice t (relabel w)
      B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a v =
        beta (δ,relabel w) * fderiv ℝ (fun p => fluxScale δ * fluxShape (referenceDiskProjection p)) a v +
          G δ * v 2) :
    UngaugedVacuumFormData B (spatiallyRelabeledBoozerChart X relabel phase) s
      (referenceDiskProjection ⁻¹' s) physicalRegion G fluxScale (fun p => beta (p.1,relabel p.2))
      (fun w => -phase (relabel w)) (fluxShape ∘ relabel) (fun _ => 0) := by
  let Y := spatiallyRelabeledBoozerChart X relabel phase
  let F := spatialBoozerRelabel relabel phase
  let V := referenceDiskProjection ⁻¹' s
  have hV : IsOpen V := hs.preimage referenceDiskProjection.continuous
  have hSlice (w : Transverse) (hw : w ∈ s) (t : ℝ) : transverseSlice t w ∈ V := by
    change referenceDiskProjection (transverseSlice t w) ∈ s
    rwa [referenceDiskProjection_slice]
  have hEq : EqOn (fun a => Y (0,a)) centeredCylindricalChart V := by
    intro a ha
    have h := hAligned (referenceDiskProjection a) ha (a 2)
    change X (0,transverseSlice (a 2-phase (relabel (referenceDiskProjection a)))
      (relabel (referenceDiskProjection a))) = centeredCylindricalChart a
    simpa only [transverseSlice_reconstruct] using h
  refine ⟨hV,hPhysical,?_,hSlice,hEq,?_,?_,hFieldReg,?_,?_,?_,?_,hG,hScale,?_⟩
  · intro a ha
    exact hMap (referenceDiskProjection a) ha (a 2-phase (relabel (referenceDiskProjection a)))
  · exact centeredCylindricalChart_contDiff.contDiffOn.congr hEq
  · intro a ha
    exact (spatiallyRelabeledBoozerChart_variation
      (hJoint (referenceDiskProjection a) ha (a 2-phase (relabel (referenceDiskProjection a))))
      (hR _ ha).1 (hR _ ha).2
      (hVariation (referenceDiskProjection a) ha (a 2-phase (relabel (referenceDiskProjection a))))).contDiffWithinAt
  · intro a ha
    have hChange := spatialBoozerRelabel_contDiffAt ((hR _ ha).1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))
      ((hR _ ha).2.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))
    have hPair : ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ℝ => (p.1,F p.2)) (0,a) :=
      contDiff_fst.contDiffAt.prodMk (hChange.comp (0,a) contDiff_snd.contDiffAt)
    exact (hJoint _ ha (a 2-phase (relabel (referenceDiskProjection a)))).comp (0,a) hPair
  · intro w hw
    exact ((((hR w hw).2.comp w (hR w hw).1).neg).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffWithinAt
  · intro w hw
    exact ((hFlux w hw).comp w ((hR w hw).1.of_le (by norm_num))).contDiffWithinAt
  · intro w hw
    exact (hBeta w hw).comp (0,w) (contDiff_fst.contDiffAt.prodMk
      (((hR w hw).1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).comp (0,w) contDiff_snd.contDiffAt))
  · intro w hw t i
    let a := transverseSlice t w
    let b := transverseSlice (t-phase (relabel w)) (relabel w)
    let v : Vec3 ℝ := Pi.single i 1
    have ha : referenceDiskProjection a = w := referenceDiskProjection_slice w t
    have hF : F a = b := spatialBoozerRelabel_slice relabel phase t w
    have hJointNear : ∀ᶠ δ in 𝓝 0, DifferentiableAt ℝ X (δ,b) := by
      have hLift : ContinuousAt (fun δ : ℝ => (δ,b)) 0 := by fun_prop
      exact (hLift.tendsto.eventually ((hJoint w hw (t-phase (relabel w))).eventually (by norm_num))).mono
        (fun _ h => h.differentiableAt (by norm_num))
    have hRR : ContDiffAt ℝ 1 relabel (referenceDiskProjection a) := by
      rw [ha]
      exact (hR w hw).1.of_le (by norm_num)
    have hPP : ContDiffAt ℝ 1 phase (relabel (referenceDiskProjection a)) := by
      rw [ha]
      exact (hR w hw).2.of_le (by norm_num)
    have hFlux' : DifferentiableAt ℝ fluxShape (relabel (referenceDiskProjection a)) := by
      rw [ha]
      exact (hFlux w hw).differentiableAt (by norm_num)
    filter_upwards [hJointNear,hCov w hw (t-phase (relabel w))] with δ hDj hOldCov
    have hD : DifferentiableAt ℝ (fun p => X (δ,p)) (F a) := by
      rw [hF]
      exact hDj.comp b ((differentiableAt_const δ).prodMk differentiableAt_id)
    have hOld' (u : Vec3 ℝ) : B (δ,X (δ,F a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) (F a) u =
        beta (δ,relabel w) * fderiv ℝ (fun p => fluxScale δ * fluxShape (referenceDiskProjection p)) (F a) u +
          G δ * u 2 := by rw [hF]; exact hOldCov u
    have hNew := spatialBoozerRelabel_covariant (B := fun q => B (δ,q)) (v := v)
      (β₀ := beta (δ,relabel w)) (G := G δ) (scale := fluxScale δ) hRR hPP hFlux' hD hOld'
    dsimp only at hNew
    exact hNew.trans (by
      change _ = boozerOneForm _ _ _ _ _ _ a v
      simp [boozerOneForm,ha,Function.comp_apply,add_comm])

end GarrenBoozer.Vacuum
