import GarrenBoozer.NearAxis.ActualQuadraticClosure
import GarrenBoozer.NearAxis.PhysicalLeadingRiccati

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Matrix Set Filter
open scoped Topology

noncomputable section

private theorem leadingShape_of_actualGeometricRows
    {chart : Vec3 ℝ → Vec3 ℝ} {frame : ℝ → Fin 3 → Vec3 ℝ}
    {L κ τ : ℝ → ℝ} (pitch : DiskPolynomial ℝ) (rhsJ rhsS rhsA rhsC : ℝ → DiskPolynomial ℝ)
    (η : ℝ) (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hFrame : ∀ t, ∀ i, DifferentiableAt ℝ (fun z => frame z i) t)
    (hL : ∀ t, L t ≠ 0) (hκ : ∀ t, κ t ≠ 0)
    (hTargets : ∀ t, (rhsA t).coeff 0 = 0 ∧ (rhsC t).coeff 0 = 0 ∧
      (rhsJ t).coeff 0 = L t ∧ homogeneousComponent 1 (rhsS t) = -(C (2*(L t)^2*η)*uPoly))
    (hRows : let Q := actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame)
      ∀ t, JetEq 2 ((Q t).rawJacobian (L t) (κ t) (τ t) (rhsJ t)) 0 ∧
        JetEq 3 ((Q t).rawMetric (L t) (κ t) (τ t) pitch (rhsS t)) 0 ∧
        JetEq 3 ((Q t).rawCovariant (L t) (κ t) (τ t) pitch (rhsA t) 0) 0 ∧
        JetEq 3 ((Q t).rawCovariant (L t) (κ t) (τ t) pitch (rhsC t) 1) 0) :
    let Q := actualDiskJetData (physicalFrameOffsets chart (diskAxisCurve chart) frame)
    let a₁ := fun t => η/κ t
    let σ := fun t => a₁ t*((Q t).partial 0 1).coeff 0
    ∀ t : ℝ, a₁ t ≠ 0 ∧ homogeneousComponent 1 ((Q t).shape 0) = C (a₁ t)*uPoly ∧
      homogeneousComponent 1 ((Q t).shape 1) = C (σ t/a₁ t)*uPoly+C (1/a₁ t)*vPoly ∧
      homogeneousComponent 1 ((Q t).shape 2) = 0 := by
  intro Q a₁ σ
  have hOrder (t : ℝ) : (Q t).VanishesBelow 1 :=
    diskAxisJetData_vanishesBelow frame t ((hChart t).differentiableAt (by norm_num)) (hFrame t)
  have hZ (t : ℝ) : homogeneousComponent 1 ((Q t).shape 2) = 0 :=
    leadingLongitudinal_of_rawRows (Q t) (hOrder t) (L t) (κ t) (τ t) pitch (rhsA t) (rhsC t)
      (hL t) (hTargets t).1 (hTargets t).2.1
      (by simpa using (hRows t).2.2.1 0 (by simp)) (by simpa using (hRows t).2.2.2 0 (by simp))
  have hZφ (t : ℝ) : homogeneousComponent 1 ((Q t).toroidal 2) = 0 := by
    ext d
    by_cases hd : d.degree = 1
    · have hZero (s : ℝ) : ((Q s).shape 2).coeff d = 0 := by
        have h := congrArg (fun p : DiskPolynomial ℝ => p.coeff d) (hZ s)
        simpa [coeff_homogeneousComponent,hd] using h
      have hD := hasDerivAt_actualDiskOffsetCoefficient (φ := t) hChart hFrame 2 d (by omega)
      have h0 := hD.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hZero))
      simpa [coeff_homogeneousComponent,hd] using h0
    · simp [coeff_homogeneousComponent,hd]
  intro t
  have hX : homogeneousComponent 1 ((Q t).shape 0) = C (a₁ t)*uPoly :=
    leadingNormal_of_rawMetric (Q t) (hOrder t) (L t) (κ t) (τ t) η pitch (rhsS t)
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hL t))) (hκ t))
      (hZ t) (hZφ t) (hTargets t).2.2.2
      (by simpa only [map_zero] using (hRows t).2.1.homogeneous_eq (by decide : 1 ≤ 3))
  obtain ⟨ha,hY⟩ := leadingBinormal_of_rawJacobian (Q t) (hOrder t) (a₁ t) (L t) (κ t) (τ t)
    (rhsJ t) (hL t) hX (hTargets t).2.2.1 (by simpa using (hRows t).1 0 (by simp))
  exact ⟨ha,hX,hY,hZ t⟩

/-- The geometric compatibility equations of Proposition 1 on one
physical Boozer disk. The first ellipse, Riccati equation, the two ordered
shape steps, their particular primitives and the three curl equations all
refer to the same actual Frenet Taylor polynomials. -/
theorem physicalCompatibility_of_boozer_equilibrium
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    (B₀ N r η φ : ℝ) (hB₀ : 0 < B₀) (hr : 0 < r) (hG₀ : 0 < G 0) (hw : ι 0-N ≠ 0)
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
    let Q := actualDiskJetData (physicalFrameOffsets chart γ frame)
    let q := Q φ
    let L := curveAxisSpeed γ φ
    let κ := curveAxisCurvature γ φ
    let τ := curveAxisTorsion γ φ
    let a₁ := fun t => η/curveAxisCurvature γ t
    let σ := fun t => a₁ t*((Q t).partial 0 1).coeff 0
    let b₁ := transverseCoefficient (q.shape 1) 1 0
    let c₁ := fun t => transverseCoefficient ((Q t).shape 1) 0 1
    let h₂ := fun t => transverseCoefficient ((Q t).shape 1) 2 0
    let h₃ := fun t => transverseCoefficient ((Q t).shape 1) 3 0
    let w := ι 0-N
    let I₂ := iteratedDerivWithin 1 (I ∘ fun q : ℝ => B₀*q/2) (Icc 0 r) 0
    let W := boozerPitchTaylor ι B₀ N r
    let R := boozerGeometricTargetsTaylor ι I G β b B₀ φ r
    let F₂ := q.quadraticParticular.curlRow 2 L κ τ W (R 2) (R 3)
    let F₃ := q.cubicParticular.curlRow 3 L κ τ W (R 2) (R 3)
    let J (n : ℕ) :=
      let qX := (q.transverseTruncate n+q.homogeneousCoordinate (n+1) 2)+q.homogeneousCoordinate (n+1) 0
      homogeneousComponent n (qX.rawJacobian L κ τ (R 0))
    L = G 0/B₀ ∧
    (homogeneousComponent 1 (q.shape 0) = C (a₁ φ)*uPoly ∧
      homogeneousComponent 1 (q.shape 1) = C (σ φ/a₁ φ)*uPoly+C (1/a₁ φ)*vPoly ∧
      homogeneousComponent 1 (q.shape 2) = 0) ∧
    deriv σ φ+w*(1+(σ φ)^2+(a₁ φ)^4)-2*L*(a₁ φ)^2*(I₂/B₀-τ) = 0 ∧
    (∀ n : ℕ, 0 < n → n ≤ 2 →
      let q₀ := q.transverseTruncate n
      let qZ := q₀+q.homogeneousCoordinate (n+1) 2
      let A := homogeneousComponent n (q₀.rawCovariant L κ τ W (R 2) 0)
      let V := homogeneousComponent n (q₀.rawCovariant L κ τ W (R 3) 1)
      let S := homogeneousComponent (n+1) (qZ.rawMetric L κ τ W (R 1))
      homogeneousComponent (n+1) (q.shape 2) = -(uPoly*A+vPoly*V)*C ((((n+1 : ℕ) : ℝ)*L)⁻¹) ∧
        homogeneousComponent (n+1) (q.shape 0) = S*C ((2*L^2*κ)⁻¹) ∧
        pderiv 1 (homogeneousComponent (n+1) (q.shape 1)) = -J n*C ((L*a₁ φ)⁻¹)) ∧
    (homogeneousComponent 2 (q.quadraticParticular.shape 1) = primitiveV (-J 1*C ((L*a₁ φ)⁻¹)) ∧
      homogeneousComponent 3 (q.cubicParticular.shape 1) = primitiveV (-J 2*C ((L*a₁ φ)⁻¹))) ∧
    (h₂ φ = transverseCoefficient F₂ 0 1/(2*c₁ φ*w) ∧
      transverseCoefficient F₂ 1 0+2*(c₁ φ*deriv h₂ φ+(2*b₁*w-deriv c₁ φ)*h₂ φ) = 0) ∧
    (h₃ φ = transverseCoefficient F₃ 1 1/(6*c₁ φ*w) ∧
      transverseCoefficient F₃ 2 0+3*(c₁ φ*deriv h₃ φ+(2*b₁*w-deriv c₁ φ)*h₃ φ) = 0 ∧
      transverseCoefficient F₃ 0 2 = 0) := by
  intro γ frame Q q L κ τ a₁ σ b₁ c₁ h₂ h₃ w I₂ W R F₂ F₃ J
  let speed := curveAxisSpeed γ
  let curvature := curveAxisCurvature γ
  let torsion := curveAxisTorsion γ
  let target := fun t => boozerGeometricTargetsTaylor ι I G β b B₀ t r
  have hbNZ (t : ℝ) : b (transverseSlice t 0) ≠ 0 := hb₀ t ▸ hB₀.ne'
  have hRows (t : ℝ) : JetEq 2 ((Q t).rawJacobian (speed t) (curvature t) (torsion t) (target t 0)) 0 ∧
      JetEq 3 ((Q t).rawMetric (speed t) (curvature t) (torsion t) W (target t 1)) 0 ∧
      JetEq 3 ((Q t).rawCovariant (speed t) (curvature t) (torsion t) W (target t 2) 0) 0 ∧
      JetEq 3 ((Q t).rawCovariant (speed t) (curvature t) (torsion t) W (target t 3) 1) 0 :=
    physicalBoozer_geometricJets_of_axisChart B₀ N t r hB₀ hr hι hI hG (hB t) (hbNZ t)
      (hβ t) (hb t) hChart hInv hCurv (hTube t)
  have hSpeed (t : ℝ) : speed t = G 0/B₀ := by
    have h := diskAxisSpeed_of_metricTargetJet ι I G β b B₀ N t r (hChart t) (hInv t) (hCurv t)
      (hbNZ t) (hRows t).2.1
    rwa [hb₀ t,abs_of_pos (div_pos hG₀ hB₀)] at h
  have hL (t : ℝ) : 0 < speed t := hSpeed t ▸ div_pos hG₀ hB₀
  have hκ (t : ℝ) : curvature t ≠ 0 := (div_pos (Real.sqrt_pos.2 (hCurv t)) (hL t)).ne'
  have hFrame (t : ℝ) (i : Fin 3) : DifferentiableAt ℝ (fun z => frame z i) t :=
    diskAxisFrenetFrame_differentiableAt (hChart t) (hInv t) (hCurv t) i
  have hLeading (t : ℝ) := boozerLeadingTargets_of_actualStrength ι I G β b B₀ N t r η
    hB₀.ne' (hb₀ t) (hb₁ t)
  have hTargets (t : ℝ) : (target t 2).coeff 0 = 0 ∧ (target t 3).coeff 0 = 0 ∧
      (target t 0).coeff 0 = speed t ∧
      homogeneousComponent 1 (target t 1) = -(C (2*(speed t)^2*η)*uPoly) := by
    obtain ⟨_,hJ,hS,hA,hC,_,_⟩ := hLeading t
    rw [hSpeed t]
    exact ⟨hA,hC,hJ,hS⟩
  have hLead := leadingShape_of_actualGeometricRows
    (L := speed) (κ := curvature) (τ := torsion) W (fun t => target t 0) (fun t => target t 1)
    (fun t => target t 2) (fun t => target t 3) η hChart hFrame (fun t => (hL t).ne') hκ hTargets hRows φ
  obtain ⟨ha,hX,hY,hZ⟩ := hLead
  have hRiccati := physicalLeadingRiccati_of_boozer_equilibrium B₀ N r η φ hB₀ hr hG₀ hι hI hG
    hB hb₀ hb₁ hβ hb hChart hInv hCurv hTube
  have hOrder : q.VanishesBelow 1 :=
    diskAxisJetData_vanishesBelow frame φ ((hChart φ).differentiableAt (by norm_num)) (hFrame φ)
  have hJφ : (q.rawJacobian L κ τ (R 0)).coeff 0 = 0 := by simpa using (hRows φ).1 0 (by simp)
  have hClosureRows := And.intro hX (And.intro hJφ (hRows φ).2.2)
  have hW : W.coeff 0 = w := (hLeading φ).1
  have hJ₀ : (R 0).coeff 0 = L := (hTargets φ).2.2.1
  have hClosure₂ := actualQuadraticClosure_of_rawRows (a₁ φ) L κ τ w W (R 2) (R 3) (R 0)
    hChart hFrame (hL φ).ne' hw hW hJ₀ hClosureRows
  have hClosure₃ := actualCubicClosure_of_rawRows (a₁ φ) L κ τ w W (R 2) (R 3) (R 0)
    hChart hFrame (hL φ).ne' hw hW hJ₀ hClosureRows
  have hPart₂ := quadraticParticular_binormal_of_rawRows q (a₁ φ) L κ τ W (R 2) (R 3) (R 1) (R 0)
    hOrder ha (hL φ).ne' (hκ φ) hX (hRows φ)
  have hPart₃ := cubicParticular_binormal_of_rawRows q (a₁ φ) L κ τ W (R 2) (R 3) (R 1) (R 0)
    hOrder ha (hL φ).ne' (hκ φ) hX (hRows φ)
  refine ⟨hSpeed φ,⟨hX,hY,hZ⟩,hRiccati,?_,⟨hPart₂,hPart₃⟩,hClosure₂,hClosure₃⟩
  intro n hn hN
  have h := transverseShapeRecurrence_of_rawRows q n hn hN (a₁ φ) L κ τ W (R 2) (R 3) (R 1) (R 0)
    hOrder ha (hL φ).ne' (hκ φ) hX (hRows φ)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end
end GarrenBoozer.NearAxis
