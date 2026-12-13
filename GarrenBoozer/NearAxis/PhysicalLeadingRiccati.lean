import GarrenBoozer.NearAxis.ActualLeadingRiccati
import GarrenBoozer.NearAxis.BoozerProfileAxis
import GarrenBoozer.NearAxis.PhysicalAngularAxisSpeed

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Matrix Set Filter
open scoped Topology

noncomputable section

private theorem transverseInverse_axisCoeff (n : ℕ) (p : DiskPolynomial ℝ) (h : p.coeff 0 ≠ 0) :
    (transverseInverse n p).coeff 0 = (p.coeff 0)⁻¹ := by
  have hprod := transverseInverse_correct n p h 0 (by simp)
  change constantCoeff (transverseInverse n p*p) = constantCoeff (1 : DiskPolynomial ℝ) at hprod
  change constantCoeff (transverseInverse n p) = (p.coeff 0)⁻¹
  rw [map_mul,map_one,constantCoeff_eq] at hprod
  rw [← one_div]
  exact (eq_div_iff h).mpr hprod

private theorem boozerFluxCombinationTaylor_linear_zero (ι I G : ℝ → ℝ) (B₀ r : ℝ) :
    homogeneousComponent 1 (boozerFluxCombinationTaylor ι I G B₀ r) = 0 := by
  let q : DiskPolynomial ℝ := radiusSquaredPolynomial
  have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
  have hq : VanishesBelow 2 q := vanishesBelow_of_homogeneous ((hu.pow 2).add (hv.pow 2))
  have hq₂ : VanishesBelow 2 (q^2) := by
    rw [pow_two]
    exact (hq.mul hq).mono (by decide)
  have hConst (c : ℝ) : homogeneousComponent 1 (C c : DiskPolynomial ℝ) = 0 :=
    homogeneousComponent_eq_zero _ _ (by simp)
  have hRight (p : DiskPolynomial ℝ) : homogeneousComponent 1 (p*q) = 0 :=
    (hq.mul_left p).homogeneousComponent_eq_zero (by decide)
  have hRight₂ (p : DiskPolynomial ℝ) : homogeneousComponent 1 (p*q^2) = 0 :=
    (hq₂.mul_left p).homogeneousComponent_eq_zero (by decide)
  unfold boozerFluxCombinationTaylor
  change homogeneousComponent 1 ((C _+C _*q+C _*q^2)+_*q) = 0
  simp only [map_add,hConst,hRight,hRight₂,add_zero]

/-- For arbitrary normalized flux scale, the actual finite scalar targets
have precisely the constant and linear coefficients used in the first
ellipse and Riccati equations. -/
theorem boozerLeadingTargets_of_actualStrength (ι I G : ℝ → ℝ) (β b : Vec3 ℝ → ℝ)
    (B₀ N φ r η : ℝ) (hB₀ : B₀ ≠ 0)
    (hb₀ : b (transverseSlice φ 0) = B₀)
    (hb₁ : homogeneousComponent 1 (diskTaylor (b ∘ transverseSlice φ) 3) = C (B₀*η)*uPoly) :
    let W := boozerPitchTaylor ι B₀ N r
    let R := boozerGeometricTargetsTaylor ι I G β b B₀ φ r
    let I₂ := iteratedDerivWithin 1 (I ∘ fun q : ℝ => B₀*q/2) (Icc 0 r) 0
    let L₀ := G 0/B₀
    let T₀ := G 0/B₀^2
    let β₀ := B₀*β (transverseSlice φ 0)
    W.coeff 0 = ι 0-N ∧ (R 0).coeff 0 = L₀ ∧
      homogeneousComponent 1 (R 1) = -(C (2*L₀^2*η)*uPoly) ∧
      (R 2).coeff 0 = 0 ∧ (R 3).coeff 0 = 0 ∧
      homogeneousComponent 1 (R 2) = C T₀*(C β₀*uPoly-C I₂*vPoly) ∧
      homogeneousComponent 1 (R 3) = C T₀*(C β₀*vPoly+C I₂*uPoly) := by
  intro W R I₂ L₀ T₀ β₀
  let q : DiskPolynomial ℝ := radiusSquaredPolynomial
  let H := boozerFluxCombinationTaylor ι I G B₀ r
  let bp := diskTaylor (b ∘ transverseSlice φ) 3
  let βp := diskTaylor (β ∘ transverseSlice φ) 2
  let t := H*transverseInverse 3 (bp*bp)
  let s := H*transverseInverse 3 bp
  let i : DiskPolynomial ℝ := C I₂ + C (iteratedDerivWithin 2 (I ∘ fun q : ℝ => B₀*q/2)
    (Icc 0 r) 0/2)*q
  have hBp₀ : bp.coeff 0 = B₀ := (diskTaylor_coeff_zero _ _).trans hb₀
  have hBp₂ : (bp*bp).coeff 0 = B₀^2 := by
    change constantCoeff (bp*bp) = B₀^2
    rw [map_mul,show constantCoeff bp = B₀ from hBp₀,pow_two]
  have hH₀ : H.coeff 0 = G 0 := boozerFluxCombinationTaylor_axisCoeff ι I G B₀ r
  have ht₀ : t.coeff 0 = T₀ := by
    change constantCoeff (H*transverseInverse 3 (bp*bp)) = G 0/B₀^2
    rw [map_mul,show constantCoeff H = G 0 from hH₀,constantCoeff_eq,
      transverseInverse_axisCoeff _ _ (hBp₂.symm ▸ pow_ne_zero 2 hB₀),hBp₂,div_eq_mul_inv]
  have heJ : (C B₀*t).coeff 0 = L₀ := by
    rw [coeff_C_mul,ht₀]
    dsimp only [T₀,L₀]
    field_simp [hB₀]
  have hQ₀ : q.coeff 0 = 0 := by
    change constantCoeff (radiusSquaredPolynomial : DiskPolynomial ℝ) = 0
    simp [radiusSquaredPolynomial]
  have hW : W.coeff 0 = ι 0-N := by
    change constantCoeff (C ((fun q : ℝ => ι (B₀*q/2)-N) 0)+C _*q : DiskPolynomial ℝ) = _
    simp [show constantCoeff q = 0 from hQ₀]
  let b₁ := C B₀⁻¹*bp
  let H₁ := C B₀⁻¹*H
  have hb₁₀ : b₁.coeff 0 = 1 := by dsimp only [b₁]; rw [coeff_C_mul,hBp₀,inv_mul_cancel₀ hB₀]
  have hb₁₁ : homogeneousComponent 1 b₁ = C η*uPoly := by
    rw [show b₁ = C B₀⁻¹*bp by rfl,homogeneousComponent_C_mul,hb₁,← mul_assoc,← map_mul]
    rw [← mul_assoc,inv_mul_cancel₀ hB₀,one_mul]
  have hH₁₀ : H₁.coeff 0 = L₀ := by
    dsimp only [H₁,L₀]
    rw [coeff_C_mul,hH₀,div_eq_mul_inv,mul_comm]
  have hH₁₁ : homogeneousComponent 1 H₁ = 0 := by
    dsimp only [H₁]
    rw [homogeneousComponent_C_mul,boozerFluxCombinationTaylor_linear_zero,mul_zero]
  have hInv : JetEq 1 (transverseInverse 3 bp*bp) 1 :=
    fun d hd => transverseInverse_correct 3 bp (hBp₀.symm ▸ hB₀) d (by omega)
  have hMetric : JetEq 1 (b₁^2*(s*s)) (H₁^2) := by
    have hEq : b₁^2*(s*s) = H₁^2*((transverseInverse 3 bp*bp)*(transverseInverse 3 bp*bp)) := by
      dsimp only [b₁,s,H₁]
      ring
    rw [hEq]
    simpa only [one_mul,mul_one] using (show JetEq 1 (H₁^2) (H₁^2) from fun _ _ => rfl).mul
      (hInv.mul hInv)
  have hS := leadingMetricRhs_of_strength b₁ H₁ (s*s) L₀ η hb₁₀ hb₁₁ hH₁₀ hH₁₁ hMetric
  have hi₀ : i.coeff 0 = I₂ := by
    change constantCoeff (C I₂+C _*q : DiskPolynomial ℝ) = I₂
    simp [show constantCoeff q = 0 from hQ₀]
  have hβ₀' : βp.coeff 0 = β (transverseSlice φ 0) := diskTaylor_coeff_zero _ _
  have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
  have hLinear (p z : DiskPolynomial ℝ) (hz : z.IsHomogeneous 1) :
      homogeneousComponent 1 (p*z) = C (p.coeff 0)*z := by
    rw [homogeneousComponent_mul_of_homogeneous (n := 0) hz,homogeneousComponent_zero]
  let AU := C B₀*(βp*uPoly)-i*vPoly
  let AV := C B₀*(βp*vPoly)+i*uPoly
  have hau : VanishesBelow 1 AU :=
    (((vanishesBelow_of_homogeneous hu).mul_left βp).mul_left _).sub
      ((vanishesBelow_of_homogeneous hv).mul_left i)
  have hav : VanishesBelow 1 AV :=
    (((vanishesBelow_of_homogeneous hv).mul_left βp).mul_left _).add
      ((vanishesBelow_of_homogeneous hu).mul_left i)
  have hAU : homogeneousComponent 1 (t*AU) = C T₀*(C β₀*uPoly-C I₂*vPoly) := by
    rw [homogeneousComponent_mul_of_order hau,ht₀]
    dsimp only [AU]
    rw [map_sub,homogeneousComponent_C_mul,hLinear βp _ hu,hLinear i _ hv,hi₀,hβ₀',← mul_assoc,← map_mul]
  have hAV : homogeneousComponent 1 (t*AV) = C T₀*(C β₀*vPoly+C I₂*uPoly) := by
    rw [homogeneousComponent_mul_of_order hav,ht₀]
    dsimp only [AV]
    rw [map_add,homogeneousComponent_C_mul,hLinear βp _ hv,hLinear i _ hu,hi₀,hβ₀',← mul_assoc,← map_mul]
  change W.coeff 0 = _ ∧ (C B₀*t).coeff 0 = _ ∧ homogeneousComponent 1 (s*s) = _ ∧
    (t*AU).coeff 0 = 0 ∧ (t*AV).coeff 0 = 0 ∧ _
  exact ⟨hW,heJ,hS,(hau.mul_left t) 0 (by simp),(hav.mul_left t) 0 (by simp),hAU,hAV⟩

/-- Curvature is `C¹` at a regular `C³` axis of positive curvature. -/
theorem curveAxisCurvature_contDiffAt_one {γ : ℝ → Vec3 ℝ} {φ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ φ) (hSpeed : 0 < deriv γ φ ⬝ᵥ deriv γ φ)
    (hCurv : 0 < deriv (curveAxisTangent γ) φ ⬝ᵥ deriv (curveAxisTangent γ) φ) :
    ContDiffAt ℝ 1 (curveAxisCurvature γ) φ := by
  have hVelocity : ContDiffAt ℝ 2 (deriv γ) φ := hγ.derivWithin (by norm_num)
  have hTangent : ContDiffAt ℝ 2 (curveAxisTangent γ) φ := contDiffAt_unitCurveVector hVelocity hSpeed
  have hTangentDeriv : ContDiffAt ℝ 1 (deriv (curveAxisTangent γ)) φ :=
    hTangent.derivWithin (by norm_num)
  exact (contDiffAt_curveVectorLength hTangentDeriv hCurv).div
    ((contDiffAt_curveVectorLength hVelocity hSpeed).of_le (by norm_num)) (Real.sqrt_pos.2 hSpeed).ne'

/-- The Riccati equation of a real regular Boozer disk with positive
toroidal orientation, using the actual finite coefficients of the field
strength, radial covector and chart. -/
theorem physicalLeadingRiccati_of_boozer_equilibrium
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    (B₀ N r η φ : ℝ) (hB₀ : 0 < B₀) (hr : 0 < r) (hG₀ : 0 < G 0)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*r/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*r/2))) (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*r/2)))
    (hB : ∀ t : ℝ, ContinuousAt B (chart (transverseSlice t 0)))
    (hb₀ : ∀ t : ℝ, b (transverseSlice t 0) = B₀)
    (hb₁ : ∀ t : ℝ, homogeneousComponent 1 (diskTaylor (b ∘ transverseSlice t) 3) = C (B₀*η)*uPoly)
    (hβ : ∀ t : ℝ, ContDiffAt ℝ 2 β (transverseSlice t 0))
    (hb : ∀ t : ℝ, ContDiffAt ℝ 3 b (transverseSlice t 0))
    (hChart : ∀ t : ℝ, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hInv : ∀ t : ℝ, (fderiv ℝ chart (transverseSlice t 0)).IsInvertible)
    (hCurv : ∀ t : ℝ, let v := deriv (curveAxisTangent (diskAxisCurve chart)) t; 0 < v ⬝ᵥ v)
    (hTube : ∀ t : ℝ, ∀ u : Transverse, u ≠ 0 → ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      ∃ χ rad, BoozerEquilibriumAt B chart p b β χ rad ι I G P (transverseSlice t (e • u)) B₀ N) :
    let γ := diskAxisCurve chart
    let frame := fun t => ![curveAxisNormal γ t,curveAxisBinormal γ t,curveAxisTangent γ t]
    let f := physicalFrameOffsets chart γ frame
    let L := curveAxisSpeed γ
    let κ := curveAxisCurvature γ
    let τ := curveAxisTorsion γ
    let a₁ := fun t => η/κ t
    let σ := fun t => a₁ t*((actualDiskJetData f t).partial 0 1).coeff 0
    let I₂ := iteratedDerivWithin 1 (I ∘ fun q : ℝ => B₀*q/2) (Icc 0 r) 0
    deriv σ φ+(ι 0-N)*(1+(σ φ)^2+(a₁ φ)^4)-2*L φ*(a₁ φ)^2*(I₂/B₀-τ φ) = 0 := by
  intro γ frame f L κ τ a₁ σ I₂
  let W := boozerPitchTaylor ι B₀ N r
  let R := fun t => boozerGeometricTargetsTaylor ι I G β b B₀ t r
  have hBnonzero (t : ℝ) : b (transverseSlice t 0) ≠ 0 := hb₀ t ▸ hB₀.ne'
  have hRows (t : ℝ) :
      let q := actualDiskJetData f t
      JetEq 2 (q.rawJacobian (L t) (κ t) (τ t) (R t 0)) 0 ∧
      JetEq 3 (q.rawMetric (L t) (κ t) (τ t) W (R t 1)) 0 ∧
      JetEq 3 (q.rawCovariant (L t) (κ t) (τ t) W (R t 2) 0) 0 ∧
      JetEq 3 (q.rawCovariant (L t) (κ t) (τ t) W (R t 3) 1) 0 :=
    physicalBoozer_geometricJets_of_axisChart B₀ N t r hB₀ hr hι hI hG (hB t) (hBnonzero t)
      (hβ t) (hb t) hChart hInv hCurv (hTube t)
  have hSpeed (t : ℝ) : L t = G 0/B₀ := by
    have h := diskAxisSpeed_of_metricTargetJet ι I G β b B₀ N t r (hChart t) (hInv t) (hCurv t)
      (hBnonzero t) (hRows t).2.1
    rwa [hb₀ t,abs_of_pos (div_pos hG₀ hB₀)] at h
  have hL (t : ℝ) : 0 < L t := hSpeed t ▸ div_pos hG₀ hB₀
  have hκ (t : ℝ) : κ t ≠ 0 := (div_pos (Real.sqrt_pos.2 (hCurv t)) (hL t)).ne'
  have hFrame (t : ℝ) (j : Fin 3) : DifferentiableAt ℝ (fun z => frame z j) t :=
    diskAxisFrenetFrame_differentiableAt (hChart t) (hInv t) (hCurv t) j
  have hκDiff : DifferentiableAt ℝ κ φ := (curveAxisCurvature_contDiffAt_one
    (diskAxisCurve_contDiff (hChart φ))
    (diskAxisCurve_positiveSpeed ((hChart φ).differentiableAt (by norm_num)) (hInv φ))
    (hCurv φ)).differentiableAt (by norm_num)
  have hLeading (t : ℝ) := boozerLeadingTargets_of_actualStrength ι I G β b B₀ N t r η
    hB₀.ne' (hb₀ t) (hb₁ t)
  have hTargets (t : ℝ) : (R t 2).coeff 0 = 0 ∧ (R t 3).coeff 0 = 0 ∧
      (R t 0).coeff 0 = L t ∧ homogeneousComponent 1 (R t 1) = -(C (2*(L t)^2*η)*uPoly) := by
    obtain ⟨_,hJ,hS,hA,hC,_,_⟩ := hLeading t
    rw [hSpeed t]
    exact ⟨hA,hC,hJ,hS⟩
  obtain ⟨hPitch,_,_,_,_,hA,hC⟩ := hLeading φ
  have hRiccati := actualLeadingRiccati_of_rawRows
    (L := L) (κ := κ) (τ := τ) (pitch := fun _ => W) (rhsJ := fun t => R t 0)
    (rhsS := fun t => R t 1) (rhsA := fun t => R t 2) (rhsC := fun t => R t 3)
    η (ι 0-N) (B₀*β (transverseSlice φ 0)) I₂ (G 0/B₀^2) hChart hFrame
    (fun t => (hL t).ne') hκ hκDiff hTargets hPitch hA hC hRows
  have hT₀ : G 0/B₀^2 = L φ/B₀ := by rw [hSpeed φ]; field_simp [hB₀.ne']
  change deriv σ φ+(ι 0-N)*(1+(σ φ)^2+(a₁ φ)^4)-2*(a₁ φ)^2*((G 0/B₀^2)*I₂-L φ*τ φ) = 0 at hRiccati
  rw [hT₀] at hRiccati
  linear_combination hRiccati

end
end GarrenBoozer.NearAxis
