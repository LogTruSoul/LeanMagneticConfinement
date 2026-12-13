import GarrenBoozer.NearAxis.ActualBoozerJets
import GarrenBoozer.NearAxis.PhysicalProfileJets

/-! Construction of the regularized right-hand side jets from the
manuscript's finite profile regularity at a chosen toroidal angle. -/

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Set Filter Matrix
open scoped Topology

noncomputable section

/-- The genuine normalized pitch jet, in the radial variable (u²+v²). -/
def boozerPitchTaylor (ι : ℝ → ℝ) (B₀ N a : ℝ) : DiskPolynomial ℝ :=
  let w := fun q : ℝ => ι (B₀*q/2)-N
  C (w 0)+C (iteratedDerivWithin 1 w (Icc 0 a) 0)*radiusSquaredPolynomial

theorem boozerPitchTaylor_peano {ι : ℝ → ℝ} (B₀ N a : ℝ)
    (hB₀ : 0 < B₀) (ha : 0 < a) (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2))) :
    DiskPeano 2 (fun y => ι (B₀*diskRadiusSquared y/2)-N) (boozerPitchTaylor ι B₀ N a) := by
  let g := fun q : ℝ => B₀*q/2
  have hg : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
  have hm : MapsTo g (Icc 0 a) (Icc 0 (B₀*a/2)) := by
    intro q hq
    exact ⟨div_nonneg (mul_nonneg hB₀.le hq.1) (by norm_num),
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq.2 hB₀.le) (by norm_num)⟩
  exact diskPeano_firstOrderFluxProfile ha ((hι.comp hg.contDiffOn hm).sub contDiffOn_const)

def boozerFluxCombinationTaylor (ι I G : ℝ → ℝ) (B₀ a : ℝ) : DiskPolynomial ℝ :=
  let scale := fun q : ℝ => B₀*q/2
  let q := radiusSquaredPolynomial
  let g := C ((G ∘ scale) 0) + C (iteratedDerivWithin 1 (G ∘ scale) (Icc 0 a) 0)*q +
    C (iteratedDerivWithin 2 (G ∘ scale) (Icc 0 a) 0 / 2)*q^2
  let i := C (iteratedDerivWithin 1 (I ∘ scale) (Icc 0 a) 0) +
    C (iteratedDerivWithin 2 (I ∘ scale) (Icc 0 a) 0 / 2)*q
  let p := C ((ι ∘ scale) 0) + C (iteratedDerivWithin 1 (ι ∘ scale) (Icc 0 a) 0)*q
  g+(truncate 2 (p*i))*q

/-- One common polynomial representation of the actual finite flux,
strength and regular covector data. Each coefficient is an explicit
expression in finitely many transverse and one-sided flux derivatives. -/
def boozerGeometricTargetsTaylor (ι I G : ℝ → ℝ) (β b : Vec3 ℝ → ℝ)
    (B₀ φ a : ℝ) : Fin 4 → DiskPolynomial ℝ :=
  let Iq := I ∘ fun q : ℝ => B₀*q/2
  let pH := boozerFluxCombinationTaylor ι I G B₀ a
  let bp := diskTaylor (b ∘ transverseSlice φ) 3
  let βp := diskTaylor (β ∘ transverseSlice φ) 2
  let t := pH*transverseInverse 3 (bp*bp)
  let s := pH*transverseInverse 3 bp
  let i := C (iteratedDerivWithin 1 Iq (Icc 0 a) 0) +
    C (iteratedDerivWithin 2 Iq (Icc 0 a) 0 / 2)*radiusSquaredPolynomial
  ![C B₀*t, s*s, t*(C B₀*(βp*X 0)-i*X 1), t*(C B₀*(βp*X 1)+i*X 0)]

/-- All regularized scalar target jets of the four geometric Boozer
equations. In this statement the one-sided flux profiles are written on
the interval in physical ψ, and are rescaled inside the proof. -/
theorem boozerGeometricTargets_peano_explicit {ι I G : ℝ → ℝ} {β b : Vec3 ℝ → ℝ}
    (B₀ N φ a : ℝ) (hB₀ : 0 < B₀) (ha : 0 < a)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hI₀ : I 0 = 0) (hb₀ : b (transverseSlice φ 0) ≠ 0)
    (hβ : ContDiffAt ℝ 2 β (transverseSlice φ 0))
    (hb : ContDiffAt ℝ 3 b (transverseSlice φ 0)) :
    let c := fun w => evaluateDiskCoordinates (transverseSlice φ w) B₀ N ι I G β b
    let P := boozerPitchTaylor ι B₀ N a
    let R := boozerGeometricTargetsTaylor ι I G β b B₀ φ a
    (
      DiskPeano 2 (fun w => (c w).iota-(c w).helicity) P ∧
      PeanoJet 2 (boozerGeometricTargets c 0) (R 0) ∧
      PeanoJet 3 (boozerGeometricTargets c 1) (R 1) ∧
      PeanoJet 3 (boozerGeometricTargets c 2) (R 2) ∧
      PeanoJet 3 (boozerGeometricTargets c 3) (R 3)) := by
  intro c P R
  let scale := fun q : ℝ => B₀*q/2
  let Iq := I ∘ scale
  let Gq := G ∘ scale
  let iq := ι ∘ scale
  let wq := fun q => iq q-N
  let bDisk := b ∘ transverseSlice φ
  let betaDisk := β ∘ transverseSlice φ
  let H := fun w => Gq (diskRadiusSquared w)+iq (diskRadiusSquared w)*Iq (diskRadiusSquared w)
  have hscale (n : WithTop ℕ∞) : ContDiff ℝ n scale := by
    dsimp [scale]
    fun_prop
  have hmaps : MapsTo scale (Icc 0 a) (Icc 0 (B₀*a/2)) := by
    intro q hq
    exact ⟨div_nonneg (mul_nonneg hB₀.le hq.1) (by norm_num),
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq.2 hB₀.le) (by norm_num)⟩
  have hIq : ContDiffOn ℝ 2 Iq (Icc 0 a) := hI.comp (hscale 2).contDiffOn hmaps
  have hGq : ContDiffOn ℝ 2 Gq (Icc 0 a) := hG.comp (hscale 2).contDiffOn hmaps
  have hiq : ContDiffOn ℝ 1 iq (Icc 0 a) := hι.comp (hscale 1).contDiffOn hmaps
  have hI0 : Iq 0 = 0 := by simp [Iq, scale, hI₀]
  have hslice (n : WithTop ℕ∞) : ContDiffAt ℝ n (transverseSlice φ) 0 :=
    transverseInclusion.contDiff.contDiffAt.add contDiffAt_const
  have hbD : ContDiffAt ℝ 3 bDisk 0 := hb.comp 0 (hslice 3)
  have hβD : ContDiffAt ℝ 2 betaDisk 0 := hβ.comp 0 (hslice 2)
  let bp := diskTaylor bDisk 3
  have hbP := (diskPeano_diskTaylor hbD).toPeanoJet
  have hcp : bp.coeff 0 ≠ 0 := by rw [diskTaylor_coeff_zero]; exact hb₀
  let pH := boozerFluxCombinationTaylor ι I G B₀ a
  have hHP : PeanoJet 3 H pH :=
    (diskPeano_ghProfile ha hGq hIq hiq hI0).toPeanoJet.weaken (by decide)
  let T := fun w => H w / (bDisk w)^2
  let t := pH*transverseInverse 3 (bp*bp)
  have hq₂ : (bp*bp).coeff 0 ≠ 0 := by
    change constantCoeff (bp*bp) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hcp hcp
  have ht : PeanoJet 3 T t := by
    have h := hHP.div_by_transverseInverse (hbP.mul hbP)
      (hbD.continuousAt.mul hbD.continuousAt) (mul_ne_zero hb₀ hb₀) hq₂
    convert h using 1
    funext w
    simp [T, pow_two]
  obtain ⟨hS, hJ⟩ := geometry_target_peano hHP hbP hbD.continuousAt hb₀ hcp B₀
  obtain ⟨hA, hC⟩ := covariant_targets_peano ha B₀ ht hβD hIq hI0
  have hψ (w : Transverse) : diskPsi B₀ (transverseSlice φ w) = scale (diskRadiusSquared w) := by
    simp [diskPsi, transverseSlice_coordinates, scale, diskRadiusSquared]
  have hq (w : Transverse) : (c w).q = diskRadiusSquared w := by
    simp [c, evaluateDiskCoordinates, DiskCoordinates.q, transverseSlice_coordinates, diskRadiusSquared]
  have hpitch : (fun w => (c w).iota-(c w).helicity) = fun w => wq (diskRadiusSquared w) := by
    funext w
    simp [c, evaluateDiskCoordinates, hψ, wq, iq]
  have hrel (w : Transverse) : (c w).H = H w := by
    simp [c, evaluateDiskCoordinates, DiskCoordinates.H, H, hψ, Iq, Gq, iq]
  have htRel (w : Transverse) : (c w).T = T w := by
    change (c w).H/(bDisk w)^2 = H w/(bDisk w)^2
    rw [hrel]
  have hu (w : Transverse) : (c w).u = w 0 := by
    simp [c, evaluateDiskCoordinates, transverseSlice_coordinates]
  have hv (w : Transverse) : (c w).v = w 1 := by
    simp [c, evaluateDiskCoordinates, transverseSlice_coordinates]
  have hi (w : Transverse) : (c w).I = Iq (diskRadiusSquared w) := by
    change I (diskPsi B₀ (transverseSlice φ w)) = Iq (diskRadiusSquared w)
    rw [hψ]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpitch]
    exact boozerPitchTaylor_peano B₀ N a hB₀ ha hι
  · have he : boozerGeometricTargets c 0 = fun w => B₀*(H w/(bDisk w)^2) := by
      funext w
      change B₀*(c w).T = B₀*T w
      rw [htRel]
    rw [he]
    exact hJ.weaken (by decide)
  · have he : boozerGeometricTargets c 1 = fun w => (H w/bDisk w)^2 := by
      funext w
      change ((c w).H/bDisk w)^2 = (H w/bDisk w)^2
      rw [hrel]
    rw [he]
    exact hS
  · have he : boozerGeometricTargets c 2 = fun w =>
        T w*(B₀*betaDisk w*w 0-Iq (diskRadiusSquared w)*w 1/(diskRadiusSquared w)) := by
      funext w
      change (c w).T*(B₀*betaDisk w*(c w).u-(c w).I*(c w).v/(c w).q) = _
      rw [htRel, hu, hv, hi, hq]
    rw [he]
    exact hA
  · have he : boozerGeometricTargets c 3 = fun w =>
        T w*(B₀*betaDisk w*w 1+Iq (diskRadiusSquared w)*w 0/(diskRadiusSquared w)) := by
      funext w
      change (c w).T*(B₀*betaDisk w*(c w).v+(c w).I*(c w).u/(c w).q) = _
      rw [htRel, hu, hv, hi, hq]
    rw [he]
    exact hC

theorem boozerGeometricTargets_peano {ι I G : ℝ → ℝ} {β b : Vec3 ℝ → ℝ}
    (B₀ N φ a : ℝ) (hB₀ : 0 < B₀) (ha : 0 < a)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hI₀ : I 0 = 0) (hb₀ : b (transverseSlice φ 0) ≠ 0)
    (hβ : ContDiffAt ℝ 2 β (transverseSlice φ 0))
    (hb : ContDiffAt ℝ 3 b (transverseSlice φ 0)) :
    let c := fun w => evaluateDiskCoordinates (transverseSlice φ w) B₀ N ι I G β b
    ∃ (P : DiskPolynomial ℝ) (R : Fin 4 → DiskPolynomial ℝ),
      DiskPeano 2 (fun w => (c w).iota-(c w).helicity) P ∧
      PeanoJet 2 (boozerGeometricTargets c 0) (R 0) ∧
      PeanoJet 3 (boozerGeometricTargets c 1) (R 1) ∧
      PeanoJet 3 (boozerGeometricTargets c 2) (R 2) ∧
      PeanoJet 3 (boozerGeometricTargets c 3) (R 3) :=
  ⟨boozerPitchTaylor ι B₀ N a, boozerGeometricTargetsTaylor ι I G β b B₀ φ a,
    boozerGeometricTargets_peano_explicit B₀ N φ a hB₀ ha hι hI hG hI₀ hb₀ hβ hb⟩

/-- A fixed-angle geometric part of Proposition 1, using the original
pointwise equilibrium law and the one-sided finite flux-profile
regularity. The manufactured right-hand sides have the Taylor expansions
of the physical scalar targets. -/
theorem actualBoozer_geometricJets_from_transverseProfiles {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β : Vec3 ℝ → ℝ} {ι I G P₀ : ℝ → ℝ}
    (B₀ N φ L κ τ a : ℝ) (f : Fin 3 → Vec3 ℝ → ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (hB₀ : 0 < B₀) (ha : 0 < a)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hI₀ : I 0 = 0) (hb₀ : b (transverseSlice φ 0) ≠ 0)
    (hβ : ContDiffAt ℝ 2 β (transverseSlice φ 0))
    (hb : ContDiffAt ℝ 3 b (transverseSlice φ 0))
    (hf : ∀ i, ContDiffAt ℝ 4 (meridionalOffsets f φ i) 0)
    (hfTor : ∀ i, ContDiffAt ℝ 3 (meridionalOffsetsToroidal f φ i) 0)
    (hF : Fᵀ*F = 1) (ho : F.det = 1)
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let y := r • w
      let z := transverseSlice φ y
      chartFrame chart z = (actualFrenetTangents f φ L κ τ y).changeBasis F ∧
        ∃ χ rad, BoozerEquilibriumAt B chart p b β χ rad ι I G P₀ z B₀ N) :
    let c := fun w => evaluateDiskCoordinates (transverseSlice φ w) B₀ N ι I G β b
    let q := actualDiskJetData f φ
    ∃ (P : DiskPolynomial ℝ) (R : Fin 4 → DiskPolynomial ℝ),
      DiskPeano 2 (fun w => (c w).iota-(c w).helicity) P ∧
      PeanoJet 2 (boozerGeometricTargets c 0) (R 0) ∧
      PeanoJet 3 (boozerGeometricTargets c 1) (R 1) ∧
      PeanoJet 3 (boozerGeometricTargets c 2) (R 2) ∧
      PeanoJet 3 (boozerGeometricTargets c 3) (R 3) ∧
      JetEq 2 (q.rawJacobian L κ τ (R 0)) 0 ∧
      JetEq 3 (q.rawMetric L κ τ P (R 1)) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 2) 0) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 3) 1) 0 := by
  intro c q
  obtain ⟨P, R, hP, hJ, hS, hA, hC⟩ :=
    boozerGeometricTargets_peano B₀ N φ a hB₀ ha hι hI hG hI₀ hb₀ hβ hb
  exact ⟨P, R, hP, hJ, hS, hA, hC,
    actualBoozer_geometricJets_of_mhd_transverseRegularity B₀ N f φ L κ τ F P R
      hf hfTor hF ho hTube hP hJ hS hA hC⟩

theorem actualBoozer_geometricJets_from_finiteProfiles {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β : Vec3 ℝ → ℝ} {ι I G P₀ : ℝ → ℝ}
    (B₀ N φ L κ τ a : ℝ) (f : Fin 3 → Vec3 ℝ → ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (hB₀ : 0 < B₀) (ha : 0 < a)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hI₀ : I 0 = 0) (hb₀ : b (transverseSlice φ 0) ≠ 0)
    (hβ : ContDiffAt ℝ 2 β (transverseSlice φ 0))
    (hb : ContDiffAt ℝ 3 b (transverseSlice φ 0))
    (hf : ∀ i, ContDiffAt ℝ 4 (f i) (transverseSlice φ 0))
    (hF : Fᵀ*F = 1) (ho : F.det = 1)
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let y := r • w
      let z := transverseSlice φ y
      chartFrame chart z = (actualFrenetTangents f φ L κ τ y).changeBasis F ∧
        ∃ χ rad, BoozerEquilibriumAt B chart p b β χ rad ι I G P₀ z B₀ N) :
    let c := fun w => evaluateDiskCoordinates (transverseSlice φ w) B₀ N ι I G β b
    let q := actualDiskJetData f φ
    ∃ (P : DiskPolynomial ℝ) (R : Fin 4 → DiskPolynomial ℝ),
      DiskPeano 2 (fun w => (c w).iota-(c w).helicity) P ∧
      PeanoJet 2 (boozerGeometricTargets c 0) (R 0) ∧
      PeanoJet 3 (boozerGeometricTargets c 1) (R 1) ∧
      PeanoJet 3 (boozerGeometricTargets c 2) (R 2) ∧
      PeanoJet 3 (boozerGeometricTargets c 3) (R 3) ∧
      JetEq 2 (q.rawJacobian L κ τ (R 0)) 0 ∧
      JetEq 3 (q.rawMetric L κ τ P (R 1)) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 2) 0) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P (R 3) 1) 0 :=
  actualBoozer_geometricJets_from_transverseProfiles B₀ N φ L κ τ a f F hB₀ ha hι hI hG hI₀ hb₀ hβ hb
    (meridionalOffsets_contDiffAt f φ hf) (meridionalOffsetsToroidal_contDiffAt f φ hf) hF ho hTube

end

end GarrenBoozer.NearAxis
