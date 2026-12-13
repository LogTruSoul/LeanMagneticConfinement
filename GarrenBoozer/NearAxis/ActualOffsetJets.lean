import GarrenBoozer.NearAxis.DiskTaylorDerivative
import GarrenBoozer.NearAxis.PeanoResidualRows

/-! Actual C⁴ disk offsets supply the polynomial tangent input to the
geometric residuals. Toroidal differentiation is taken on the real chart
before restricting to the chosen meridional slice. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Geometry Matrix

/-- The three scalar offsets in normal–binormal–tangent order. -/
def meridionalOffsets (f : Fin 3 → Vec3 ℝ → ℝ) (φ : ℝ) : Fin 3 → Transverse → ℝ :=
  fun i w => f i (transverseSlice φ w)

/-- The corresponding genuine first toroidal derivatives. -/
noncomputable def meridionalOffsetsToroidal (f : Fin 3 → Vec3 ℝ → ℝ) (φ : ℝ) :
    Fin 3 → Transverse → ℝ :=
  fun i w => fderiv ℝ (f i) (transverseSlice φ w) basisPhi

private theorem transverseSlice_contDiffAt (φ : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (transverseSlice φ) 0 :=
  transverseInclusion.contDiff.contDiffAt.add contDiffAt_const

theorem meridionalOffsets_contDiffAt (f : Fin 3 → Vec3 ℝ → ℝ) (φ : ℝ)
    (h : ∀ i, ContDiffAt ℝ 4 (f i) (transverseSlice φ 0)) :
    ∀ i, ContDiffAt ℝ 4 (meridionalOffsets f φ i) 0 :=
  fun i => (h i).comp 0 (transverseSlice_contDiffAt φ 4)

theorem meridionalOffsetsToroidal_contDiffAt (f : Fin 3 → Vec3 ℝ → ℝ) (φ : ℝ)
    (h : ∀ i, ContDiffAt ℝ 4 (f i) (transverseSlice φ 0)) :
    ∀ i, ContDiffAt ℝ 3 (meridionalOffsetsToroidal f φ i) 0 := by
  intro i
  have hf := (h i).fderiv_right (by norm_num : (3 : WithTop ℕ∞)+1 ≤ 4)
  exact (hf.clm_apply contDiffAt_const).comp 0 (transverseSlice_contDiffAt φ 3)

/-- The finite polynomials recording the actual offsets and their first
toroidal derivatives. Four transverse orders of the offsets suffice. -/
noncomputable def actualDiskJetData (f : Fin 3 → Vec3 ℝ → ℝ) (φ : ℝ) : DiskJetData ℝ :=
  ⟨fun i => diskTaylor (meridionalOffsets f φ i) 4,
   fun i => diskTaylor (meridionalOffsetsToroidal f φ i) 3⟩

theorem actualDisk_tangentPartial_of_transverseRegularity (f : Fin 3 → Vec3 ℝ → ℝ)
    (φ : ℝ) (j : Fin 2) (h : ∀ i, ContDiffAt ℝ 4 (meridionalOffsets f φ i) 0) :
    PeanoVector 3 (fun i => transversePartial (meridionalOffsets f φ i) j)
      ((actualDiskJetData f φ).partial j) := by
  intro i
  have hx := h i
  have hp : ContDiffAt ℝ 3 (transversePartial (meridionalOffsets f φ i) j) 0 :=
    (hx.fderiv_right (by norm_num : (3 : WithTop ℕ∞)+1 ≤ 4)).clm_apply contDiffAt_const
  have ht := (diskPeano_diskTaylor hp).toPeanoJet
  have horder : (3 : WithTop ℕ∞)+1 = 4 := by norm_num
  rw [diskTaylor_transversePartial (n := 3) (horder.symm ▸ hx) j] at ht
  exact ht

theorem actualDisk_tangentPartial (f : Fin 3 → Vec3 ℝ → ℝ) (φ : ℝ) (j : Fin 2)
    (h : ∀ i, ContDiffAt ℝ 4 (f i) (transverseSlice φ 0)) :
    PeanoVector 3 (fun i => transversePartial (meridionalOffsets f φ i) j)
      ((actualDiskJetData f φ).partial j) :=
  actualDisk_tangentPartial_of_transverseRegularity f φ j (meridionalOffsets_contDiffAt f φ h)

/-- Pointwise Frenet components of the actual toroidal chart tangent. -/
noncomputable def actualDiskToroidalTangent (f : Fin 3 → Vec3 ℝ → ℝ)
    (φ L κ τ : ℝ) : Fin 3 → Transverse → ℝ :=
  let X := meridionalOffsets f φ
  let Xφ := meridionalOffsetsToroidal f φ
  ![Xφ 0 - (fun _ => L*τ)*X 1 + (fun _ => L*κ)*X 2,
    Xφ 1 + (fun _ => L*τ)*X 0,
    (fun _ => L) + (Xφ 2 - (fun _ => L*κ)*X 0)]

theorem actualDisk_toroidalTangent_of_transverseRegularity (f : Fin 3 → Vec3 ℝ → ℝ) (φ L κ τ : ℝ)
    (h : ∀ i, ContDiffAt ℝ 4 (meridionalOffsets f φ i) 0)
    (hTor : ∀ i, ContDiffAt ℝ 3 (meridionalOffsetsToroidal f φ i) 0) :
    PeanoVector 3 (actualDiskToroidalTangent f φ L κ τ)
      ((actualDiskJetData f φ).toroidalTangent L κ τ) := by
  have hX (i : Fin 3) : PeanoJet 3 (meridionalOffsets f φ i) ((actualDiskJetData f φ).shape i) :=
    (diskPeano_diskTaylor (h i)).toPeanoJet.weaken (by decide)
  have hXφ (i : Fin 3) : PeanoJet 3 (meridionalOffsetsToroidal f φ i)
      ((actualDiskJetData f φ).toroidal i) :=
    (diskPeano_diskTaylor (hTor i)).toPeanoJet
  let q := actualDiskJetData f φ
  have h₀ := ((hXφ 0).sub ((PeanoJet.const 3 (L*τ)).mul (hX 1))).add
    ((PeanoJet.const 3 (L*κ)).mul (hX 2))
  have h₁ := (hXφ 1).add ((PeanoJet.const 3 (L*τ)).mul (hX 0))
  have h₂ := (PeanoJet.const 3 L).add ((hXφ 2).sub ((PeanoJet.const 3 (L*κ)).mul (hX 0)))
  intro j
  change PeanoJet 3 (actualDiskToroidalTangent f φ L κ τ j) (q.toroidalTangent L κ τ j)
  fin_cases j
  · simpa [actualDiskToroidalTangent, q, DiskJetData.toroidalTangent, DiskJetData.toroidalChange] using h₀
  · simpa [actualDiskToroidalTangent, q, DiskJetData.toroidalTangent, DiskJetData.toroidalChange] using h₁
  · simpa [actualDiskToroidalTangent, q, DiskJetData.toroidalTangent, DiskJetData.toroidalChange] using h₂

theorem actualDisk_toroidalTangent (f : Fin 3 → Vec3 ℝ → ℝ) (φ L κ τ : ℝ)
    (h : ∀ i, ContDiffAt ℝ 4 (f i) (transverseSlice φ 0)) :
    PeanoVector 3 (actualDiskToroidalTangent f φ L κ τ)
      ((actualDiskJetData f φ).toroidalTangent L κ τ) :=
  actualDisk_toroidalTangent_of_transverseRegularity f φ L κ τ
    (meridionalOffsets_contDiffAt f φ h) (meridionalOffsetsToroidal_contDiffAt f φ h)

end GarrenBoozer.NearAxis
