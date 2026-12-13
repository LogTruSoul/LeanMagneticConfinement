import GarrenBoozer.NearAxis.ActualFrenetFrame
import GarrenBoozer.Geometry.BoozerEquilibrium

/-! From the pointwise Boozer geometric rows to genuine Taylor polynomials
of a C⁴ Frenet disk at one toroidal angle. -/

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Matrix Filter
open scoped Topology

noncomputable section

def actualFrenetTangents (f : Fin 3 → Vec3 ℝ → ℝ) (φ L κ τ : ℝ) (w : Transverse) :
    TangentFrame ℝ :=
  ⟨fun j => transversePartial (meridionalOffsets f φ j) 0 w,
   fun j => transversePartial (meridionalOffsets f φ j) 1 w,
   fun j => actualDiskToroidalTangent f φ L κ τ j w⟩

def boozerGeometricTargets (c : Transverse → DiskCoordinates ℝ) (j : Fin 4) (w : Transverse) : ℝ :=
  let z := c w
  ![z.B₀ * z.T, (z.H/z.b)^2, z.T*(z.B₀*z.beta*z.u-z.I*z.v/z.q),
    z.T*(z.B₀*z.beta*z.v+z.I*z.u/z.q)] j

private theorem dotProduct_disk_apply (U V : Fin 3 → Transverse → ℝ) (w : Transverse) :
    (U ⬝ᵥ V) w = (fun j => U j w) ⬝ᵥ (fun j => V j w) := by
  simp [dotProduct, Fin.sum_univ_three]

private theorem cross_disk_apply (U V Φ : Fin 3 → Transverse → ℝ) (w : Transverse) :
    ((U ⨯₃ V) ⬝ᵥ Φ) w =
      ((fun j => U j w) ⨯₃ (fun j => V j w)) ⬝ᵥ (fun j => Φ j w) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]

/-- The actual chart-to-polynomial geometric reduction. The hypotheses for
the regularized scalar targets refer to the given physical profiles. The
input pointwise equations are those supplied by rawResiduals_of_mhd_offAxis. -/
theorem actualBoozer_geometricJets_of_transverseRegularity {chart : Vec3 ℝ → Vec3 ℝ}
    (f : Fin 3 → Vec3 ℝ → ℝ) (φ L κ τ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (c : Transverse → DiskCoordinates ℝ) (P : DiskPolynomial ℝ)
    (R : Fin 4 → DiskPolynomial ℝ)
    (hf : ∀ i, ContDiffAt ℝ 4 (meridionalOffsets f φ i) 0)
    (hfTor : ∀ i, ContDiffAt ℝ 3 (meridionalOffsetsToroidal f φ i) 0)
    (hF : Fᵀ*F = 1) (ho : F.det = 1)
    (hcoords : ∀ w, (c w).u = w 0 ∧ (c w).v = w 1)
    (hPitch : DiskPeano 2 (fun w => (c w).iota-(c w).helicity) P)
    (hJ : PeanoJet 2 (boozerGeometricTargets c 0) (R 0))
    (hS : PeanoJet 3 (boozerGeometricTargets c 1) (R 1))
    (hA : PeanoJet 3 (boozerGeometricTargets c 2) (R 2))
    (hC : PeanoJet 3 (boozerGeometricTargets c 3) (R 3))
    (hRaw : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let y := r • w
      let e := chartFrame chart (transverseSlice φ y)
      let z := c y
      e = (actualFrenetTangents f φ L κ τ y).changeBasis F ∧
        e.jacobian = boozerGeometricTargets c 0 y ∧
        e.D z ⬝ᵥ e.D z = boozerGeometricTargets c 1 y ∧
        e.D z ⬝ᵥ e.eU = boozerGeometricTargets c 2 y ∧
        e.D z ⬝ᵥ e.eV = boozerGeometricTargets c 3 y) :
    let q := actualDiskJetData f φ
    JetEq 2 (q.rawJacobian L κ τ (R 0)) 0 ∧
      JetEq 3 (q.rawMetric L κ τ P (R 1)) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 2) 0) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 3) 1) 0 := by
  intro q
  refine polynomialFrenetRows_of_pointwise q L κ τ
    (actualDisk_tangentPartial_of_transverseRegularity f φ 0 hf)
    (actualDisk_tangentPartial_of_transverseRegularity f φ 1 hf)
    (actualDisk_toroidalTangent_of_transverseRegularity f φ L κ τ hf hfTor)
    hPitch hJ hS hA hC ?_
  intro D w hw
  filter_upwards [hRaw w hw] with r hr
  let y := r • w
  let e := actualFrenetTangents f φ L κ τ y
  let z := c y
  obtain ⟨he, hj, hs, ha, hc⟩ := hr
  rw [he] at hj hs ha hc
  obtain ⟨hj₀, hs₀, ha₀, hc₀⟩ := e.changeBasis_rows F hF ho z
  have hd : (fun j => D j (r • w)) = e.D z := by
    change (fun j => e.ePhi j + (z.iota-z.helicity)*y 0*e.eV j -
      (z.iota-z.helicity)*y 1*e.eU j) = e.D z
    funext j
    simp [TangentFrame.D, TangentFrame.lift, DiskCoordinates.direction, z,
      (hcoords y).1, (hcoords y).2, smul_eq_mul]
    ring
  rw [cross_disk_apply, dotProduct_disk_apply, dotProduct_disk_apply, dotProduct_disk_apply]
  change e.jacobian = _ ∧ _ ⬝ᵥ _ = _ ∧ _ ⬝ᵥ e.eU = _ ∧ _ ⬝ᵥ e.eV = _
  rw [hd]
  exact ⟨hj₀.symm.trans hj, hs₀.symm.trans hs, ha₀.symm.trans ha, hc₀.symm.trans hc⟩

/-- At a fixed toroidal angle, an exact MHD field written in a regular
Boozer disk supplies the four geometric polynomial identities. The local
polar branch is chosen separately near each off-axis point. -/
theorem actualBoozer_geometricJets {chart : Vec3 ℝ → Vec3 ℝ}
    (f : Fin 3 → Vec3 ℝ → ℝ) (φ L κ τ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (c : Transverse → DiskCoordinates ℝ) (P : DiskPolynomial ℝ)
    (R : Fin 4 → DiskPolynomial ℝ)
    (hf : ∀ i, ContDiffAt ℝ 4 (f i) (transverseSlice φ 0))
    (hF : Fᵀ*F = 1) (ho : F.det = 1)
    (hcoords : ∀ w, (c w).u = w 0 ∧ (c w).v = w 1)
    (hPitch : DiskPeano 2 (fun w => (c w).iota-(c w).helicity) P)
    (hJ : PeanoJet 2 (boozerGeometricTargets c 0) (R 0))
    (hS : PeanoJet 3 (boozerGeometricTargets c 1) (R 1))
    (hA : PeanoJet 3 (boozerGeometricTargets c 2) (R 2))
    (hC : PeanoJet 3 (boozerGeometricTargets c 3) (R 3))
    (hRaw : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let y := r • w
      let e := chartFrame chart (transverseSlice φ y)
      let z := c y
      e = (actualFrenetTangents f φ L κ τ y).changeBasis F ∧
        e.jacobian = boozerGeometricTargets c 0 y ∧
        e.D z ⬝ᵥ e.D z = boozerGeometricTargets c 1 y ∧
        e.D z ⬝ᵥ e.eU = boozerGeometricTargets c 2 y ∧
        e.D z ⬝ᵥ e.eV = boozerGeometricTargets c 3 y) :
    let q := actualDiskJetData f φ
    JetEq 2 (q.rawJacobian L κ τ (R 0)) 0 ∧
      JetEq 3 (q.rawMetric L κ τ P (R 1)) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 2) 0) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 3) 1) 0 :=
  actualBoozer_geometricJets_of_transverseRegularity f φ L κ τ F c P R
    (meridionalOffsets_contDiffAt f φ hf) (meridionalOffsetsToroidal_contDiffAt f φ hf)
    hF ho hcoords hPitch hJ hS hA hC hRaw

theorem actualBoozer_geometricJets_of_mhd_transverseRegularity {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β : Vec3 ℝ → ℝ} {ι I G P₀ : ℝ → ℝ} (B₀ N : ℝ)
    (f : Fin 3 → Vec3 ℝ → ℝ) (φ L κ τ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (P : DiskPolynomial ℝ) (R : Fin 4 → DiskPolynomial ℝ)
    (hf : ∀ i, ContDiffAt ℝ 4 (meridionalOffsets f φ i) 0)
    (hfTor : ∀ i, ContDiffAt ℝ 3 (meridionalOffsetsToroidal f φ i) 0)
    (hF : Fᵀ*F = 1) (ho : F.det = 1)
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let y := r • w
      let a := transverseSlice φ y
      chartFrame chart a = (actualFrenetTangents f φ L κ τ y).changeBasis F ∧
        ∃ χ rad, BoozerEquilibriumAt B chart p b β χ rad ι I G P₀ a B₀ N) :
    let c := fun w => evaluateDiskCoordinates (transverseSlice φ w) B₀ N ι I G β b
    DiskPeano 2 (fun w => (c w).iota-(c w).helicity) P →
    PeanoJet 2 (boozerGeometricTargets c 0) (R 0) →
    PeanoJet 3 (boozerGeometricTargets c 1) (R 1) →
    PeanoJet 3 (boozerGeometricTargets c 2) (R 2) →
    PeanoJet 3 (boozerGeometricTargets c 3) (R 3) →
    let q := actualDiskJetData f φ
    JetEq 2 (q.rawJacobian L κ τ (R 0)) 0 ∧
      JetEq 3 (q.rawMetric L κ τ P (R 1)) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 2) 0) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 3) 1) 0 := by
  intro c hPitch hJ hS hA hC q
  have hcoords (w : Transverse) : (c w).u = w 0 ∧ (c w).v = w 1 := by
    simp [c, evaluateDiskCoordinates, transverseSlice_coordinates]
  refine actualBoozer_geometricJets_of_transverseRegularity (chart := chart) f φ L κ τ F c P R
    hf hfTor hF ho hcoords hPitch hJ hS hA hC ?_
  intro w hw
  filter_upwards [hTube w hw] with r hr
  obtain ⟨he, χ, rad, h⟩ := hr
  obtain ⟨hj, hs, ha, hc, _⟩ := h.residuals
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · simpa [boozerGeometricTargets, c, evaluateDiskCoordinates] using hj
  · simpa [boozerGeometricTargets, c] using hs
  · simpa [boozerGeometricTargets, c, evaluateDiskCoordinates] using ha
  · simpa [boozerGeometricTargets, c, evaluateDiskCoordinates] using hc

theorem actualBoozer_geometricJets_of_mhd {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β : Vec3 ℝ → ℝ} {ι I G P₀ : ℝ → ℝ} (B₀ N : ℝ)
    (f : Fin 3 → Vec3 ℝ → ℝ) (φ L κ τ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (P : DiskPolynomial ℝ) (R : Fin 4 → DiskPolynomial ℝ)
    (hf : ∀ i, ContDiffAt ℝ 4 (f i) (transverseSlice φ 0))
    (hF : Fᵀ*F = 1) (ho : F.det = 1)
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let y := r • w
      let a := transverseSlice φ y
      chartFrame chart a = (actualFrenetTangents f φ L κ τ y).changeBasis F ∧
        ∃ χ rad, BoozerEquilibriumAt B chart p b β χ rad ι I G P₀ a B₀ N) :
    let c := fun w => evaluateDiskCoordinates (transverseSlice φ w) B₀ N ι I G β b
    DiskPeano 2 (fun w => (c w).iota-(c w).helicity) P →
    PeanoJet 2 (boozerGeometricTargets c 0) (R 0) →
    PeanoJet 3 (boozerGeometricTargets c 1) (R 1) →
    PeanoJet 3 (boozerGeometricTargets c 2) (R 2) →
    PeanoJet 3 (boozerGeometricTargets c 3) (R 3) →
    let q := actualDiskJetData f φ
    JetEq 2 (q.rawJacobian L κ τ (R 0)) 0 ∧
      JetEq 3 (q.rawMetric L κ τ P (R 1)) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 2) 0) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 3) 1) 0 :=
  actualBoozer_geometricJets_of_mhd_transverseRegularity B₀ N f φ L κ τ F P R
    (meridionalOffsets_contDiffAt f φ hf) (meridionalOffsetsToroidal_contDiffAt f φ hf) hF ho hTube

end

end GarrenBoozer.NearAxis
