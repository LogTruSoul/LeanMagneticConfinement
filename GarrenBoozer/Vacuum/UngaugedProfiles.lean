import GarrenBoozer.Vacuum.PeriodicBoozerGauge
import GarrenBoozer.Vacuum.ChartFamilyBounds

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

/-- The projection onto the two non-angular reference labels. -/
def referenceDiskProjection : Vec3 ℝ →L[ℝ] Transverse :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 3 => ℝ) i.castSucc)

theorem referenceDiskProjection_slice (w : Transverse) (t : ℝ) :
    referenceDiskProjection (transverseSlice t w) = w := by
  ext i
  fin_cases i <;> simp [referenceDiskProjection,transverseSlice_coordinates]

/-- The original toroidal coordinate may differ by an angle-independent
shift from the geometric angle used to align the reference chart. -/
noncomputable def shiftedToroidalLabel (shift : Transverse → ℝ) (a : Vec3 ℝ) : ℝ :=
  a 2 + shift (referenceDiskProjection a)

/-- The desired covariant component in normalized reference labels, with
the radial covariant term kept ungauged. -/
noncomputable def ungaugedCovectorProfile (G scale : ℝ → ℝ) (beta : ℝ × Transverse → ℝ)
    (shift fluxShape : Transverse → ℝ) (i : Fin 3) (δ : ℝ) (w : Transverse) : ℝ :=
  let v : Vec3 ℝ := Pi.single i 1
  G δ * (v 2 + fderiv ℝ shift w (referenceDiskProjection v)) +
    beta (δ,w) * (scale δ * fderiv ℝ fluxShape w (referenceDiskProjection v))

/-- A flux-only vacuum covariant Boozer form in shifted reference labels
gives precisely the angle-independent row needed in the physical estimate. -/
theorem ungaugedCovectorProfile_of_vacuumForm
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {G scale : ℝ → ℝ} {beta : ℝ × Transverse → ℝ}
    {shift fluxShape : Transverse → ℝ} {θ : Vec3 ℝ → ℝ} {w : Transverse} {t : ℝ} {i : Fin 3}
    (hShift : DifferentiableAt ℝ shift w) (hFlux : DifferentiableAt ℝ fluxShape w)
    (hForm : let a := transverseSlice t w
      let v : Vec3 ℝ := Pi.single i 1
      (fun δ => B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a v) =ᶠ[𝓝 0]
        fun δ => boozerOneForm (fun p => scale δ * fluxShape (referenceDiskProjection p))
          θ (shiftedToroidalLabel shift) (fun p => beta (δ,referenceDiskProjection p))
          (fun _ => 0) (fun _ => G δ) a v) :
    let a := transverseSlice t w
    let v : Vec3 ℝ := Pi.single i 1
    (fun δ => B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a v) =ᶠ[𝓝 0]
      fun δ => ungaugedCovectorProfile G scale beta shift fluxShape i δ w := by
  let a := transverseSlice t w
  let v : Vec3 ℝ := Pi.single i 1
  have ha : referenceDiskProjection a = w := referenceDiskProjection_slice w t
  have hShift' : DifferentiableAt ℝ shift (referenceDiskProjection a) := ha.symm ▸ hShift
  have hFlux' : DifferentiableAt ℝ fluxShape (referenceDiskProjection a) := ha.symm ▸ hFlux
  have hDShift := hShift'.hasFDerivAt.comp a referenceDiskProjection.hasFDerivAt
  have hDFlux := hFlux'.hasFDerivAt.comp a referenceDiskProjection.hasFDerivAt
  have hToroidal := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
    (x := a)
  have hLabel : fderiv ℝ (shiftedToroidalLabel shift) a v = v 2 + fderiv ℝ shift w (referenceDiskProjection v) := by
    rw [show fderiv ℝ (shiftedToroidalLabel shift) a = _ from (hToroidal.add hDShift).fderiv]
    change v 2 + fderiv ℝ shift (referenceDiskProjection a) (referenceDiskProjection v) = _
    rw [ha]
  have hFluxD (δ : ℝ) : fderiv ℝ (fun p => scale δ * fluxShape (referenceDiskProjection p)) a v =
      scale δ * fderiv ℝ fluxShape w (referenceDiskProjection v) := by
    erw [(hDFlux.const_mul (scale δ)).fderiv]
    change scale δ * fderiv ℝ fluxShape (referenceDiskProjection a) (referenceDiskProjection v) = _
    rw [ha]
  filter_upwards [hForm] with δ hδ
  change B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a v = _
  rw [hδ]
  simp only [boozerOneForm,zero_mul,zero_add]
  change G δ * fderiv ℝ (shiftedToroidalLabel shift) a v +
    beta (δ,referenceDiskProjection a) *
      fderiv ℝ (fun p => scale δ * fluxShape (referenceDiskProjection p)) a v = _
  rw [hLabel,hFluxD,ha]
  rfl

/-- First derivatives of the ungauged profiles need only a twice
differentiable shift and flux shape, plus C² of the disk representative of
β; the derivative of the radial covariant term need not be C³. -/
theorem ungaugedCovectorProfile_variation_differentiable {G scale : ℝ → ℝ}
    {beta : ℝ × Transverse → ℝ} {shift fluxShape : Transverse → ℝ} {s : Set Transverse}
    (hs : IsOpen s) (hShift : ContDiffOn ℝ 2 shift s) (hFlux : ContDiffOn ℝ 2 fluxShape s)
    (hBeta : ∀ w ∈ s, ContDiffAt ℝ 2 beta (0,w))
    (hG : DifferentiableAt ℝ G 0) (hScale : DifferentiableAt ℝ scale 0) (i : Fin 3) :
    DifferentiableOn ℝ (fun w => deriv (fun δ => ungaugedCovectorProfile G scale beta shift fluxShape i δ w) 0) s := by
  let v : Vec3 ℝ := Pi.single i 1
  let τ := fun w => v 2 + fderiv ℝ shift w (referenceDiskProjection v)
  let σ := fun w => fderiv ℝ fluxShape w (referenceDiskProjection v)
  have hτ : DifferentiableOn ℝ τ s := (differentiableOn_const (c := v 2)).add
    (((hShift.fderiv_of_isOpen hs (show (1:WithTop ℕ∞)+1 ≤ 2 by norm_num)).clm_apply
      (g := fun _ => referenceDiskProjection v) contDiffOn_const).differentiableOn (by norm_num))
  have hσ : DifferentiableOn ℝ σ s :=
    ((hFlux.fderiv_of_isOpen hs (show (1:WithTop ℕ∞)+1 ≤ 2 by norm_num)).clm_apply
      (g := fun _ => referenceDiskProjection v) contDiffOn_const).differentiableOn (by norm_num)
  have hβVar : DifferentiableOn ℝ (familyVariation beta) s := fun w hw =>
    (familyVariation_differentiable (hBeta w hw)).differentiableWithinAt
  have hβBase : DifferentiableOn ℝ (fun w => beta (0,w)) s := by
    intro w hw
    have hSlice : DifferentiableAt ℝ (fun w : Transverse => ((0 : ℝ),w)) w := by fun_prop
    exact (((hBeta w hw).differentiableAt (by norm_num)).comp w hSlice).differentiableWithinAt
  have hRegular := ((differentiableOn_const (c := deriv G 0)).mul hτ).add
    (((hβVar.mul (differentiableOn_const (c := scale 0))).add
      (hβBase.mul (differentiableOn_const (c := deriv scale 0)))).mul hσ)
  apply hRegular.congr
  intro w hw
  have hβDer := hasDerivAt_familyVariation ((hBeta w hw).differentiableAt (by norm_num))
  have hD := (hG.hasDerivAt.mul_const (τ w)).add ((hβDer.mul hScale.hasDerivAt).mul_const (σ w))
  have hEq : (fun δ => G δ * τ w + (beta (δ,w) * scale δ) * σ w) =
      (fun δ => ungaugedCovectorProfile G scale beta shift fluxShape i δ w) := by
    funext δ
    simp only [ungaugedCovectorProfile,τ,σ,v]
    ring
  change HasDerivAt (fun δ => G δ * τ w + (beta (δ,w) * scale δ) * σ w) _ 0 at hD
  rw [hEq] at hD
  exact hD.deriv

/-- Construct the covector data for the physical bounds from the vacuum
Boozer form with its unshifted flux part and constant toroidal profile. -/
theorem UngaugedCovectorChartData.of_vacuumForm
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {G scale : ℝ → ℝ} {beta : ℝ × Transverse → ℝ}
    {shift fluxShape : Transverse → ℝ} {θ : Vec3 ℝ → ℝ} {s : Set Transverse}
    {chartRegion physicalRegion : Set (Vec3 ℝ)} (hs : IsOpen s)
    (hc : IsOpen chartRegion) (hu : IsOpen physicalRegion)
    (hMaps : MapsTo (fun a => X (0,a)) chartRegion physicalRegion)
    (hCoordinates : ∀ w ∈ s, ∀ t : ℝ, transverseSlice t w ∈ chartRegion)
    (hReferenceChart : EqOn (fun a => X (0,a)) centeredCylindricalChart chartRegion)
    (hX₀ : ContDiffOn ℝ 4 (fun a => X (0,a)) chartRegion)
    (hX₁ : ContDiffOn ℝ 4 (familyVariation X) chartRegion)
    (hB₀ : ContDiffOn ℝ 4 (fun x => B (0,x)) physicalRegion)
    (hX : ∀ a ∈ chartRegion, ContDiffAt ℝ 2 X (0,a))
    (hShift : ContDiffOn ℝ 2 shift s) (hFlux : ContDiffOn ℝ 2 fluxShape s)
    (hBeta : ∀ w ∈ s, ContDiffAt ℝ 2 beta (0,w))
    (hG : DifferentiableAt ℝ G 0) (hScale : DifferentiableAt ℝ scale 0)
    (hForm : ∀ w ∈ s, ∀ (t : ℝ) (i : Fin 3),
      let a := transverseSlice t w
      let v : Vec3 ℝ := Pi.single i 1
      (fun δ => B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a v) =ᶠ[𝓝 0]
        fun δ => boozerOneForm (fun p => scale δ * fluxShape (referenceDiskProjection p))
          θ (shiftedToroidalLabel shift) (fun p => beta (δ,referenceDiskProjection p))
          (fun _ => 0) (fun _ => G δ) a v) :
    UngaugedCovectorChartData B X s chartRegion physicalRegion
      (ungaugedCovectorProfile G scale beta shift fluxShape) := by
  refine ⟨hc,hu,hMaps,hCoordinates,hReferenceChart,hX₀,hX₁,hB₀,hX,?_,?_⟩
  · intro w hw t i
    exact ungaugedCovectorProfile_of_vacuumForm
      ((hShift.differentiableOn (by norm_num) w hw).differentiableAt (hs.mem_nhds hw))
      ((hFlux.differentiableOn (by norm_num) w hw).differentiableAt (hs.mem_nhds hw)) (hForm w hw t i)
  · exact ungaugedCovectorProfile_variation_differentiable hs hShift hFlux hBeta hG hScale

end GarrenBoozer.Vacuum
