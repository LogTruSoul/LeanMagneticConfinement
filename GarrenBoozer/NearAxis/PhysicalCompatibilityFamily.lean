import GarrenBoozer.NearAxis.PhysicalCompatibility
import GarrenBoozer.NearAxis.PhysicalGeometricAmplitude
import GarrenBoozer.NearAxis.PhysicalWeakPressureVariation
import GarrenBoozer.NearAxis.RetainedAmplitudeGeometry
import GarrenBoozer.NearAxis.FrenetFourierCoefficients
import GarrenBoozer.NearAxis.PeriodicDiskGerm

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Matrix Filter Set AddCircle
open scoped Topology

noncomputable section

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

local notation "Angle" => AddCircle (2*Real.pi)

set_option synthInstance.maxHeartbeats 60000 in
/-- The geometric and weak-pressure parameter variations from the same
actual quasi-axisymmetric Boozer family. The retained rows and their
toroidal derivative refer to the same Taylor data as the pointwise curl
relations. The weak pressure equation holds for the physical `β` also at
magnetic differential resonances. -/
theorem physicalCompatibility_of_compactFamily
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {D : Set Transverse} {δ₀ N a : ℝ}
    (hs : IsOpen s) (hδ₀ : δ₀ ∈ s) (hD : IsOpen D) (hD₀ : 0 ∈ D) (ha : 0 < a)
    {X B : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ η : ℝ → ℝ}
    (hB₀ : ContDiffAt ℝ 2 B₀ δ₀) (hB₀pos : ∀ δ ∈ s, 0 < B₀ δ)
    (hX : CompactSpatialDerivativeTraces K s 4 X) (hb : CompactSpatialDerivativeTraces K s 4 b)
    (hβ : CompactSpatialDerivativeTraces K s 2 β)
    (hK : ∀ φ ∈ Icc (0 : ℝ) (2*Real.pi), transverseSlice φ 0 ∈ K)
    (hXPer : ∀ δ ∈ s, ∀ u ∈ D, Function.Periodic (fun φ => X δ (transverseSlice φ u)) (2*Real.pi))
    (hβPer : ∀ δ ∈ s, ∀ u ∈ D, Function.Periodic (fun φ => β δ (transverseSlice φ u)) (2*Real.pi))
    (hChart : ∀ δ ∈ s, ∀ φ, ContDiffAt ℝ 4 (X δ) (transverseSlice φ 0))
    (hbSlice : ∀ δ ∈ s, ∀ φ, ContDiffAt ℝ 3 (b δ) (transverseSlice φ 0))
    (hβTube : ∀ δ ∈ s, ∀ u ∈ D, ∀ φ, ContDiffAt ℝ 2 (β δ) (transverseSlice φ u))
    (hInv : ∀ δ ∈ s, ∀ φ, (fderiv ℝ (X δ) (transverseSlice φ 0)).IsInvertible)
    (hCurv : ∀ δ ∈ s, ∀ φ, let v := deriv (curveAxisTangent (diskAxisCurve (X δ))) φ; 0 < v ⬝ᵥ v)
    (hB : ∀ δ ∈ s, ∀ φ, ContinuousAt (B δ) (X δ (transverseSlice φ 0)))
    (hQA : ∀ δ ∈ s, ∀ u ∈ D, ∀ φ, b δ (transverseSlice φ u) = b δ (transverseSlice 0 u))
    (hb₀ : ∀ δ ∈ s, b δ (transverseSlice 0 0) = B₀ δ)
    (hb₁ : ∀ δ ∈ s, ∀ φ,
      homogeneousComponent 1 (diskTaylor (b δ ∘ transverseSlice φ) 3) = C (B₀ δ*η δ)*uPoly)
    (hι₀ : ContDiffOn ℝ 2 (fun δ => ι δ 0) s) (hG₀ : ContDiffAt ℝ 2 (fun δ => G δ 0) δ₀)
    (hGpos : 0 < G δ₀ 0) (hw₀ : ι δ₀ 0-N ≠ 0)
    (hι : ∀ δ ∈ s, ContDiffOn ℝ 1 (ι δ) (Icc 0 (B₀ δ*a/2)))
    (hProfiles : ∀ δ ∈ s, ∀ f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ)),
      ContDiffOn ℝ 2 (f δ) (Icc 0 (B₀ δ*a/2)))
    (hD₂ : ∀ f ∈ ({ι,I,G,P} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 1 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0) δ₀)
    (hD₄ : ∀ f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 2 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0/2) δ₀)
    (hTube : ∀ δ ∈ s, ∀ u ∈ D, u ≠ 0 → ∀ φ, ∃ χ rad,
      BoozerEquilibriumAt (B δ) (X δ) (p δ) (b δ) (β δ) χ rad
        (ι δ) (I δ) (G δ) (P δ) (transverseSlice φ u) (B₀ δ) N) :
    let U := uniformTraceFunctions (X := Angle) δ₀
    let F := uniformParameterAmplitudeHom (X := Angle) δ₀
    let γ δ := diskAxisCurve (X δ)
    let frame δ φ := ![curveAxisNormal (γ δ) φ,curveAxisBinormal (γ δ) φ,curveAxisTangent (γ δ) φ]
    let q δ := actualDiskJetData (physicalFrameOffsets (X δ) (γ δ) (frame δ))
    let pitch δ := boozerPitchTaylor (ι δ) (B₀ δ) N a
    let target δ φ := boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) φ a
    let source δ := magneticPressureSourceTargetJet (ι δ) (I δ) (G δ) (P δ) (β δ) (b δ) (B₀ δ) N 0 a
    ∃ (Q : DiskJetData U) (L κ τ : U) (W : DiskPolynomial U) (R : Fin 4 → DiskPolynomial U),
      (∀ δ ∈ s, ∀ φ : ℝ,
        let E := parameterTraceEvaluation δ₀ δ (φ : Angle)
        Q.map E = (q δ φ).map Complex.ofRealHom ∧
        E L = (curveAxisSpeed (γ δ) φ : ℂ) ∧ E κ = (curveAxisCurvature (γ δ) φ : ℂ) ∧
        E τ = (curveAxisTorsion (γ δ) φ : ℂ) ∧
        MvPolynomial.map E W = MvPolynomial.map Complex.ofRealHom (pitch δ) ∧
        ∀ j, MvPolynomial.map E (R j) = MvPolynomial.map Complex.ofRealHom (target δ φ j)) ∧
      (⟨(Q.map F).truncateShapeCubic,F L,F κ,F τ,MvPolynomial.map F W,MvPolynomial.map F (R 2),
        MvPolynomial.map F (R 3),MvPolynomial.map F (R 1),MvPolynomial.map F (R 0)⟩ :
          RetainedGeometricJet _).Compatible ∧
      (∀ (i : Fin 3) (j : Fin 2 →₀ ℕ) (m : ℤ),
        let v := Q.truncateShapeCubic.map F
        let u := (v.shape i).coeff j
        let vφ := (v.toroidal i).coeff j
        fourierCoefficientCLM m vφ.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m u.linear ∧
        fourierCoefficientCLM m vφ.quadratic = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m u.quadratic) ∧
      (∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
        let Lφ := curveAxisSpeed (γ δ) φ
        let κφ := curveAxisCurvature (γ δ) φ
        let τφ := curveAxisTorsion (γ δ) φ
        let a₁ := fun t => η δ/curveAxisCurvature (γ δ) t
        let σ := fun t => a₁ t*((q δ t).partial 0 1).coeff 0
        let I₂ := iteratedDerivWithin 1 (I δ ∘ fun q : ℝ => B₀ δ*q/2) (Icc 0 a) 0
        let b₁ := transverseCoefficient ((q δ φ).shape 1) 1 0
        let c₁ := fun t => transverseCoefficient ((q δ t).shape 1) 0 1
        let h₂ := fun t => transverseCoefficient ((q δ t).shape 1) 2 0
        let h₃ := fun t => transverseCoefficient ((q δ t).shape 1) 3 0
        let w := ι δ 0-N
        let F₂ := (q δ φ).quadraticParticular.curlRow 2 Lφ κφ τφ (pitch δ) (target δ φ 2) (target δ φ 3)
        let F₃ := (q δ φ).cubicParticular.curlRow 3 Lφ κφ τφ (pitch δ) (target δ φ 2) (target δ φ 3)
        deriv σ φ+w*(1+(σ φ)^2+(a₁ φ)^4)-2*Lφ*(a₁ φ)^2*(I₂/B₀ δ-τφ) = 0 ∧
        (h₂ φ = transverseCoefficient F₂ 0 1/(2*c₁ φ*w) ∧
          transverseCoefficient F₂ 1 0+2*(c₁ φ*deriv h₂ φ+(2*b₁*w-deriv c₁ φ)*h₂ φ) = 0) ∧
        (h₃ φ = transverseCoefficient F₃ 1 1/(6*c₁ φ*w) ∧
          transverseCoefficient F₃ 2 0+3*(c₁ φ*deriv h₃ φ+(2*b₁*w-deriv c₁ φ)*h₃ φ) = 0 ∧
          transverseCoefficient F₃ 0 2 = 0)) ∧
      ∀ (w : Transverse), w ≠ 0 → ∃ A : ℝ → Transverse → C(Angle,ℂ),
        ∃ βCoeff restCoeff : ℕ → ℝ → C(Angle,ℂ),
          (∀ᶠ δ in 𝓝 δ₀, ContDiffAt ℝ 2 (A δ) 0 ∧
            ∀ᶠ u : Transverse in 𝓝 0, ∀ φ : ℝ, A δ u (φ : Angle) = (β δ (transverseSlice φ u) : ℂ)) ∧
          (∀ k ≤ 2, ContDiffAt ℝ 2 (βCoeff k) δ₀ ∧ ContDiffAt ℝ 2 (restCoeff k) δ₀) ∧
          (∀ k ≤ 2, ∀ᶠ δ in 𝓝 δ₀,
            βCoeff k δ = (Nat.factorial k : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => A δ (r • w)) 0 ∧
            restCoeff k δ = pitchPoloidalCoefficients (A δ) w (ι δ 0-N) k +
              ContinuousMap.const _ (eval w (homogeneousComponent k (source δ)) : ℂ)) ∧
          ∀ (m : ℤ) (k : ℕ), k ≤ 2 →
            let d := (m : ℂ)*Complex.I
            let u := uniformParameterAmplitude (βCoeff k) δ₀
            let v := uniformParameterAmplitude (restCoeff k) δ₀
            d*fourierCoefficientCLM m u.constant + fourierCoefficientCLM m v.constant = 0 ∧
            d*fourierCoefficientCLM m u.linear + fourierCoefficientCLM m v.linear = 0 ∧
            d*fourierCoefficientCLM m u.quadratic + fourierCoefficientCLM m v.quadratic = 0 := by
  intro U F γ frame q pitch target source
  have hNear := hs.mem_nhds hδ₀
  have hNearD : ∀ᶠ u in 𝓝 (0 : Transverse), u ∈ D := hD.mem_nhds hD₀
  have hXGerm δ (hδ : δ ∈ s) φ := periodicDiskGerm_of_periodicTube hNearD (hXPer δ hδ) φ
  have hβGerm δ (hδ : δ ∈ s) φ := periodicDiskGerm_of_periodicTube hNearD (hβPer δ hδ) φ
  have hbGerm δ (hδ : δ ∈ s) φ := periodicDiskGerm_of_periodicTube (T := 2*Real.pi) hNearD
    (fun u hu t => (hQA δ hδ u hu (t+2*Real.pi)).trans (hQA δ hδ u hu t).symm) φ
  have hAxis δ (hδ : δ ∈ s) φ := (hQA δ hδ 0 hD₀ φ).trans (hb₀ δ hδ)
  have hI δ (hδ : δ ∈ s) := hProfiles δ hδ I (by simp)
  have hG δ (hδ : δ ∈ s) := hProfiles δ hδ G (by simp)
  have hRaw (δ : ℝ) (hδ : δ ∈ s) (φ : ℝ) (w : Transverse) (hw : w ≠ 0) :
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∃ χ rad,
        BoozerEquilibriumAt (B δ) (X δ) (p δ) (b δ) (β δ) χ rad
          (ι δ) (I δ) (G δ) (P δ) (transverseSlice φ (r • w)) (B₀ δ) N := by
    have hc : ContinuousWithinAt (fun r : ℝ => r • w) (Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    have he := hc.tendsto.eventually (by simpa only [zero_smul] using hNearD)
    filter_upwards [he,self_mem_nhdsWithin] with r hr hp
    exact hTube δ hδ _ hr (smul_ne_zero (show 0 < r from hp).ne' hw) φ
  obtain ⟨Q,L,κ,τ,W,R,hEval,hRows⟩ := physicalGeometricAmplitude_of_compactFamily hs hδ₀ ha
    (N := N) hB₀pos hX hb hβ hK hXGerm hbGerm hβGerm hChart hbSlice
    (fun δ hd => hβTube δ hd 0 hD₀) hInv hCurv hB hAxis (fun δ hd => (hB₀pos δ hd).ne')
    hB₀ hB₀ (hι₀.contDiffAt hNear) hG₀
    (fun f hf => hD₂ f (by simp only [mem_insert_iff,mem_singleton_iff] at hf ⊢; tauto))
    (fun f hf => hD₄ f (by simp only [mem_insert_iff,mem_singleton_iff] at hf ⊢; tauto)) hι hI hG hRaw
  have hFrame δ (hd : δ ∈ s) φ i : DifferentiableAt ℝ (fun t => frame δ t i) φ :=
    diskAxisFrenetFrame_differentiableAt (hChart δ hd φ) (hInv δ hd φ) (hCurv δ hd φ) i
  have hOrder := uniformAmplitude_diskJet_vanishesBelow_one hs hδ₀ Q (by
    intro δ hd φ
    rw [(hEval δ hd φ).1]
    have hz := diskAxisJetData_vanishesBelow (frame δ) φ ((hChart δ hd φ).differentiableAt (by norm_num))
      (hFrame δ hd φ)
    intro i
    constructor
    · intro d hd'
      change (MvPolynomial.map Complex.ofRealHom ((q δ φ).shape i)).coeff d = 0
      rw [coeff_map,(hz i).1 d hd',map_zero]
    · intro d hd'
      change (MvPolynomial.map Complex.ofRealHom ((q δ φ).toroidal i)).coeff d = 0
      rw [coeff_map,(hz i).2 d hd',map_zero])
  refine ⟨Q,L,κ,τ,W,R,hEval,?_,?_,?_,?_⟩
  · exact retainedGeometricJet_of_raw_rows hOrder _ _ _ _ _ _ _ _ hRows.1 hRows.2.1 hRows.2.2.1 hRows.2.2.2
  · exact uniformFrenetOffsets_fourierCoefficients hs hδ₀ hChart hFrame Q (fun δ hd φ => (hEval δ hd φ).1)
  · have hGp : ∀ᶠ δ in 𝓝 δ₀, 0 < G δ 0 :=
      hG₀.continuousAt.eventually (eventually_gt_nhds hGpos)
    have hω := hι₀.sub (contDiffOn_const (c := N))
    have hwp : ∀ᶠ δ in 𝓝 δ₀, ι δ 0-N ≠ 0 :=
      (hω.contDiffAt hNear).continuousAt.eventually (eventually_ne_nhds hw₀)
    filter_upwards [hNear,hGp,hwp] with δ hδ hg hw
    intro φ
    obtain ⟨_,_,hRic,_,_,h₂,h₃⟩ := physicalCompatibility_of_boozer_equilibrium (B₀ δ) N a (η δ) φ
      (hB₀pos δ hδ) ha hg hw (hι δ hδ) (hI δ hδ) (hG δ hδ) (hB δ hδ) (hAxis δ hδ)
      (hb₁ δ hδ) (hβTube δ hδ 0 hD₀) (hbSlice δ hδ) (hChart δ hδ) (hInv δ hδ) (hCurv δ hδ) (hRaw δ hδ)
    exact ⟨hRic,h₂,h₃⟩
  · intro w hw
    obtain ⟨A,βCoeff,restCoeff,hA,hReg,hCoeff,hMode⟩ :=
      compactFamily_weakPressureRay_parameterVariations ha hs hδ₀ hD hD₀ hβ hK hβGerm hβTube hβPer
        hB₀ hB₀pos (hι₀.sub contDiffOn_const) hι hProfiles
        (fun f hf => hD₂ f (by simp only [mem_insert_iff,mem_singleton_iff] at hf ⊢; tauto)) hD₄
        (fun δ hd => (hChart δ hd 0).of_le (by norm_num)) (fun δ hd => hB δ hd 0)
        (fun δ hd => hb₀ δ hd ▸ (hB₀pos δ hd).ne') (fun δ hd => hbSlice δ hd 0)
        (fun δ hd u hu hu' φ => ⟨hQA δ hd u hu φ,hTube δ hd u hu hu' φ⟩) W (R 0)
        (fun δ hd => ⟨(hEval δ hd 0).2.2.2.2.1,(hEval δ hd 0).2.2.2.2.2 0⟩) w hw
    refine ⟨A,βCoeff,restCoeff,hA,hReg,hCoeff,?_⟩
    intro m k hk
    simpa only [Vacuum.angularMultiplier] using hMode m k hk

end
end GarrenBoozer.NearAxis
