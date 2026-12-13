import GarrenBoozer.NearAxis.MagneticPressureProfiles
import GarrenBoozer.NearAxis.AxisDerivativeTraces
import GarrenBoozer.NearAxis.FrenetOffsetDerivatives
import GarrenBoozer.NearAxis.UniformAmplitude
import GarrenBoozer.NearAxis.BoozerProfileAssembly
import GarrenBoozer.NearAxis.BetaDiskTraces
import GarrenBoozer.NearAxis.DiskFluxTaylor
import GarrenBoozer.NearAxis.FluxDerivativeScaling

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial AddCircle Filter Topology Set
open scoped Nat

private theorem scalarAmplitude_of_bounded_test {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    {δ₀ : ℝ} {f : ℝ → C(Θ,ℂ)} (hf : ContDiffAt ℝ 2 f δ₀)
    (L : C(Θ,ℂ) →L[ℝ] ℂ) :
    let p := uniformParameterAmplitude f δ₀
    parameterAmplitude δ₀ ⟨fun δ => L (f δ),L.contDiff.contDiffAt.comp δ₀ hf⟩ =
      ⟨L p.constant,L p.linear,L p.quadratic⟩ := by
  intro p
  apply AmplitudeTwo.ext
  · rfl
  · exact deriv_continuousTraceApply L (hf.differentiableAt (by norm_num))
  · change iteratedDeriv 2 (fun δ => L (f δ)) δ₀ / 2 =
      L ((1/2 : ℝ) • iteratedDeriv 2 f δ₀)
    rw [secondDeriv_continuousTraceApply L hf,map_smul,Complex.real_smul]
    push_cast
    ring

/-- The two parameter derivatives of a tested weak residual follow from
the residual on a parameter neighborhood and the uniform regularity of
its two genuine angular coefficient traces. -/
theorem uniformParameterAmplitude_testedPressureCoefficient {T : ℝ} [Fact (0 < T)] {δ₀ : ℝ}
    (m : ℤ) (d : ℂ) (b r : ℝ → C(AddCircle T,ℂ))
    (hb : ContDiffAt ℝ 2 b δ₀) (hr : ContDiffAt ℝ 2 r δ₀)
    (h : ∀ᶠ δ in 𝓝 δ₀, d * fourierCoefficientCLM m (b δ) + fourierCoefficientCLM m (r δ) = 0) :
    let u := uniformParameterAmplitude b δ₀
    let v := uniformParameterAmplitude r δ₀
    d*fourierCoefficientCLM m u.constant + fourierCoefficientCLM m v.constant = 0 ∧
    d*fourierCoefficientCLM m u.linear + fourierCoefficientCLM m v.linear = 0 ∧
    d*fourierCoefficientCLM m u.quadratic + fourierCoefficientCLM m v.quadratic = 0 := by
  intro u v
  let L : C(AddCircle T,ℂ) →L[ℝ] ℂ := (fourierCoefficientCLM m).restrictScalars ℝ
  let D := d • L
  let f : parameterFunctions δ₀ :=
    ⟨fun δ => D (b δ),D.contDiff.contDiffAt.comp δ₀ hb⟩
  let g : parameterFunctions δ₀ :=
    ⟨fun δ => L (r δ),L.contDiff.contDiffAt.comp δ₀ hr⟩
  have hz := parameterAmplitude_of_vanishing (f := f+g) h
  have hf : parameterAmplitude δ₀ f = ⟨D u.constant,D u.linear,D u.quadratic⟩ :=
    scalarAmplitude_of_bounded_test hb D
  have hg : parameterAmplitude δ₀ g = ⟨L v.constant,L v.linear,L v.quadratic⟩ :=
    scalarAmplitude_of_bounded_test hr L
  rw [map_add,hf,hg] at hz
  exact ⟨congrArg AmplitudeTwo.constant hz,congrArg AmplitudeTwo.linear hz,
    congrArg AmplitudeTwo.quadratic hz⟩

private theorem betaDirectionalTrace_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ}
    {β : ℝ → Vec3 ℝ → ℝ} {A : ℝ → Transverse → C(AddCircle T,ℂ)}
    (hβ : CompactSpatialDerivativeTraces K s 2 β)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => β δ (T • basisPhi + z)) =ᶠ[𝓝 (transverseSlice t 0)] β δ)
    (hSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ 2 (β δ) (transverseSlice t 0))
    (hA : ∀ δ ∈ s, ContDiffAt ℝ 2 (A δ) 0)
    (hActual : ∀ δ ∈ s, ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
      A δ u (t : AddCircle T) = (β δ (transverseSlice t u) : ℂ))
    (k : ℕ) (hk : k ≤ 2) (v : Fin k → Transverse) :
    ∃ P : ℝ → C(AddCircle T,ℂ), ContDiffOn ℝ 2 P s ∧
      ∀ δ ∈ s, P δ = iteratedFDeriv ℝ k (A δ) 0 v := by
  obtain ⟨D,hD,hDActual⟩ := axisDerivativeTrace_of_compactSpatialFamily hβ k hk hK hPer
  let E : (Vec3 ℝ [×k]→L[ℝ] ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec3 ℝ) ℝ
      (fun i => transverseInclusion (v i)))
  let P := compactTracePostcompose (K := AddCircle T) E ∘ D
  refine ⟨P,(compactTracePostcompose (K := AddCircle T) E).contDiff.comp_contDiffOn hD,?_⟩
  intro δ hδ
  ext θ
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
  let L : C(AddCircle T,ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ (t : AddCircle T)
  have hEq : L ∘ A δ =ᶠ[𝓝 0] Complex.ofRealCLM ∘ (β δ ∘ transverseSlice t) :=
    (hActual δ hδ).mono (fun u hu => hu t)
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have hReg : ContDiffAt ℝ k (β δ) (transverseSlice t 0) := (hSlice δ hδ t).of_le hk'
  have hSliceReg : ContDiffAt ℝ k (β δ ∘ transverseSlice t) 0 :=
    hReg.comp 0 (transverseInclusion.contDiff.contDiffAt.add contDiffAt_const)
  have h := (hEq.iteratedFDeriv ℝ k).eq_of_nhds
  rw [L.iteratedFDeriv_comp_left (hA δ hδ) hk',
    Complex.ofRealCLM.iteratedFDeriv_comp_left hSliceReg le_rfl] at h
  have he := congrArg (fun g : Transverse [×k]→L[ℝ] ℂ => g v) h
  change (iteratedFDeriv ℝ k (A δ) 0 v) (t : AddCircle T) =
    (iteratedFDeriv ℝ k (β δ ∘ transverseSlice t) 0 v : ℂ) at he
  change compactTracePostcompose E (D δ) (t : AddCircle T) = _
  rw [compactTracePostcompose_apply,hDActual δ hδ]
  change (iteratedFDeriv ℝ k (β δ) (transverseSlice t 0) (fun i => transverseInclusion (v i)) : ℂ) = _
  rw [← iteratedFDeriv_transverseSlice t k hReg v]
  exact he.symm

/-- The actual compact second spatial derivatives of the radial covector
give twice differentiable parameter traces of both its ordinary ray
coefficients and its two poloidal-derivative coefficients in the weak
pressure row. The construction works with the actual angular trace
chosen independently at each parameter. -/
theorem betaPressureRayCoefficients_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ}
    {β : ℝ → Vec3 ℝ → ℝ} {A : ℝ → Transverse → C(AddCircle T,ℂ)} {ω : ℝ → ℝ}
    (hβ : CompactSpatialDerivativeTraces K s 2 β)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => β δ (T • basisPhi + z)) =ᶠ[𝓝 (transverseSlice t 0)] β δ)
    (hSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ 2 (β δ) (transverseSlice t 0))
    (hA : ∀ δ ∈ s, ContDiffAt ℝ 2 (A δ) 0)
    (hActual : ∀ δ ∈ s, ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
      A δ u (t : AddCircle T) = (β δ (transverseSlice t u) : ℂ))
    (hω : ContDiffOn ℝ 2 ω s) (w : Transverse) (k : ℕ) (hk : k ≤ 2) :
    ∃ b p : ℝ → C(AddCircle T,ℂ), ContDiffOn ℝ 2 b s ∧ ContDiffOn ℝ 2 p s ∧
      ∀ δ ∈ s,
        b δ = (k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => A δ (r • w)) 0 ∧
        p δ = pitchPoloidalCoefficients (A δ) w (ω δ) k := by
  obtain ⟨B,hB,hBActual⟩ := betaDirectionalTrace_of_compactFamily hβ hK hPer hSlice hA hActual
    k hk (fun _ => w)
  let b := fun δ => (k ! : ℝ)⁻¹ • B δ
  have hb : ContDiffOn ℝ 2 b s :=
    (contDiffOn_const (c := (k ! : ℝ)⁻¹)).smul hB
  have hEval : ∀ δ ∈ s, b δ = (k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => A δ (r • w)) 0 := by
    intro δ hδ
    change (k ! : ℝ)⁻¹ • B δ = _
    rw [hBActual δ hδ, iteratedDeriv_diskRay (A δ) w k
      ((hA δ hδ).of_le (by exact_mod_cast hk))]
  suffices ∃ p : ℝ → C(AddCircle T,ℂ), ContDiffOn ℝ 2 p s ∧
      ∀ δ ∈ s, p δ = pitchPoloidalCoefficients (A δ) w (ω δ) k by
    obtain ⟨p,hp,hpActual⟩ := this
    exact ⟨b,p,hb,hp,fun δ hδ => ⟨hEval δ hδ,hpActual δ hδ⟩⟩
  interval_cases k
  · exact ⟨0,contDiffOn_const,fun δ _ => by simp [pitchPoloidalCoefficients]⟩
  · obtain ⟨P,hP,hPActual⟩ := betaDirectionalTrace_of_compactFamily hβ hK hPer hSlice hA hActual
      1 (by decide) (fun _ => poloidalGenerator w)
    refine ⟨fun δ => ω δ • P δ,hω.smul hP,fun δ hδ => ?_⟩
    change ω δ • P δ = _
    rw [hPActual δ hδ]
    simp [pitchPoloidalCoefficients,iteratedFDeriv_one_apply]
  · obtain ⟨P,hP,hPActual⟩ := betaDirectionalTrace_of_compactFamily hβ hK hPer hSlice hA hActual
      2 (by decide) ![w,poloidalGenerator w]
    refine ⟨fun δ => ω δ • P δ,hω.smul hP,fun δ hδ => ?_⟩
    change ω δ • P δ = _
    rw [hPActual δ hδ]
    simp [pitchPoloidalCoefficients,iteratedFDeriv_two_apply]

/-- The scalar source jet for the weak pressure row, expressed using
the physical pitch and Jacobian targets. -/
noncomputable def magneticPressureSourceTargetJet
    (ι I G P : ℝ → ℝ) (β b : Vec3 ℝ → ℝ) (B₀ N angle a : ℝ) : DiskPolynomial ℝ :=
  let W := boozerPitchTaylor ι B₀ N a
  let J := boozerGeometricTargetsTaylor ι I G β b B₀ angle a 0
  0 - fluxDerivativeDiskJet G B₀ a - (W+C N)*fluxDerivativeDiskJet I B₀ a -
    fluxDerivativeDiskJet P B₀ a*(C B₀⁻¹*J)

/-- The scalar source of the weak pressure residual can use the same
pitch and Jacobian target polynomials as the four geometric rows. -/
theorem magneticPressureSource_peano_of_geometricTargets
    {ι I G P : ℝ → ℝ} {β b : Vec3 ℝ → ℝ} {B₀ N a angle : ℝ}
    (hB₀ : 0 < B₀) (ha : 0 < a)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (B₀*a/2)))
    (hI₀ : I 0 = 0) (hb₀ : b (transverseSlice angle 0) ≠ 0)
    (hβ : ContDiffAt ℝ 2 β (transverseSlice angle 0))
    (hb : ContDiffAt ℝ 3 b (transverseSlice angle 0)) :
    PeanoJet 2 (magneticPressureSource B₀ ι I G P (b ∘ transverseSlice angle))
      (magneticPressureSourceTargetJet ι I G P β b B₀ N angle a) := by
  let W := boozerPitchTaylor ι B₀ N a
  let J := boozerGeometricTargetsTaylor ι I G β b B₀ angle a 0
  let c := fun w : Transverse => evaluateDiskCoordinates (transverseSlice angle w) B₀ N ι I G β b
  have hGeo := boozerGeometricTargets_peano_explicit B₀ N angle a hB₀ ha hι hI hG hI₀ hb₀ hβ hb
  have hιJet : PeanoJet 2 (fun w => (c w).iota) (W+C N) := by
    have h := hGeo.1.toPeanoJet.add (PeanoJet.const 2 N)
    have he : (fun w => (c w).iota - (c w).helicity) + (fun _ => N) =
        fun w => (c w).iota := by
      funext w
      change (c w).iota - N + N = (c w).iota
      ring
    rw [he] at h
    exact h
  have hT : PeanoJet 2 (fun w => (c w).T) (C B₀⁻¹*J) := by
    have h := (PeanoJet.const 2 B₀⁻¹).mul hGeo.2.1
    have he : (fun _ : Transverse => B₀⁻¹) * boozerGeometricTargets c 0 =
        fun w => (c w).T := by
      funext w
      change B₀⁻¹ * (B₀*(c w).T) = _
      rw [← mul_assoc,inv_mul_cancel₀ hB₀.ne',one_mul]
    rw [he] at h
    exact h
  have hG' := (diskPeano_fluxProfileDerivative hB₀ ha hG).toPeanoJet
  have hI' := (diskPeano_fluxProfileDerivative hB₀ ha hI).toPeanoJet
  have hP' := (diskPeano_fluxProfileDerivative hB₀ ha hP).toPeanoJet
  have h := (((PeanoJet.const 2 (0 : ℝ)).sub hG').sub (hιJet.mul hI')).sub (hP'.mul hT)
  convert h using 1
  · funext w
    have hψ : diskPsi B₀ (transverseSlice angle w) = B₀*diskRadiusSquared w/2 := by
      simp [diskPsi,diskRadiusSquared,transverseSlice_coordinates]
    simp only [magneticPressureSource,Pi.sub_apply,Pi.mul_apply,c,evaluateDiskCoordinates,
      DiskCoordinates.T,DiskCoordinates.H,hψ,Function.comp_apply]
  · simp only [magneticPressureSourceTargetJet,fluxDerivativeDiskJet,map_zero,W,J]

private theorem map_pressureHomogeneous {K R : Type*} [CommSemiring K] [CommSemiring R]
    (e : K →+* R) (k : ℕ) (f : DiskPolynomial K) :
    MvPolynomial.map e (homogeneousComponent k f) = homogeneousComponent k (MvPolynomial.map e f) := by
  ext j
  by_cases h : j.degree = k <;> simp [coeff_map,coeff_homogeneousComponent,h]

/-- The scalar source coefficients inherit two parameter derivatives
from the same uniform pitch and Jacobian targets and the physical
one-sided flux-profile derivatives. The output is the source evaluated
on a ray, ready to be combined with the genuine poloidal trace. -/
theorem magneticPressureSourceRayCoefficients_of_uniformTargets
    {T : ℝ} [Fact (0 < T)] {δ₀ N a : ℝ} (ha : 0 < a)
    (ι I G P : ℝ → ℝ → ℝ) (β b : ℝ → Vec3 ℝ → ℝ) (B₀ : ℝ → ℝ)
    (hB₀ : ContDiffAt ℝ 2 B₀ δ₀)
    (hPos : ∀ᶠ δ in 𝓝 δ₀, 0 < B₀ δ)
    (hProfiles : ∀ᶠ δ in 𝓝 δ₀,
      ∀ f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ)), ContDiffOn ℝ 2 (f δ) (Icc 0 (B₀ δ*a/2)))
    (hD₂ : ∀ f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 1 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0) δ₀)
    (hD₄ : ∀ f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 2 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0/2) δ₀)
    (W J : DiskPolynomial (uniformTraceFunctions (X := AddCircle T) δ₀))
    (hEval : ∀ᶠ δ in 𝓝 δ₀,
      let E := parameterTraceEvaluation δ₀ δ (0 : AddCircle T)
      MvPolynomial.map E W = MvPolynomial.map Complex.ofRealHom (boozerPitchTaylor (ι δ) (B₀ δ) N a) ∧
      MvPolynomial.map E J = MvPolynomial.map Complex.ofRealHom
        (boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) 0 a 0))
    (w : Transverse) (k : ℕ) :
    let source δ := magneticPressureSourceTargetJet (ι δ) (I δ) (G δ) (P δ) (β δ) (b δ)
      (B₀ δ) N 0 a
    ∃ s : ℝ → ℂ, ContDiffAt ℝ 2 s δ₀ ∧
      ∀ᶠ δ in 𝓝 δ₀, s δ = (eval w (homogeneousComponent k (source δ)) : ℂ) := by
  intro source
  let U := parameterFunctions δ₀
  let R (f : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f δ₀) : U :=
    ⟨fun δ => (f δ : ℂ),Complex.ofRealCLM.contDiff.contDiffAt.comp δ₀ hf⟩
  let E (δ : ℝ) : U →+* ℂ :=
    { toFun := fun f => f.val δ,
      map_zero' := rfl, map_one' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  let F := parameterTracePointEvaluation δ₀ (0 : AddCircle T)
  let q : DiskPolynomial U := uPoly^2+vPoly^2
  let invB := R (fun δ => (B₀ δ)⁻¹) (hB₀.inv hPos.self_of_nhds.ne')
  let N' := R (fun _ => N) contDiffAt_const
  let D₂ (f : ℝ → ℝ → ℝ) := fun δ =>
    iteratedDerivWithin 1 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0
  let D₄ (f : ℝ → ℝ → ℝ) := fun δ =>
    iteratedDerivWithin 2 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0/2
  let derivJet (f : ℝ → ℝ → ℝ) (hf : f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ))) : DiskPolynomial U :=
    C (R (fun δ => 2*D₂ f δ*(B₀ δ)⁻¹)
        ((contDiffAt_const.mul (hD₂ f hf)).mul (hB₀.inv hPos.self_of_nhds.ne'))) +
      C (R (fun δ => 4*D₄ f δ*(B₀ δ)⁻¹)
        ((contDiffAt_const.mul (hD₄ f hf)).mul (hB₀.inv hPos.self_of_nhds.ne'))) * q
  let G' := derivJet G (by simp)
  let I' := derivJet I (by simp)
  let P' := derivJet P (by simp)
  let S := 0 - G' - (MvPolynomial.map F W + C N')*I' - P'*(C invB*MvPolynomial.map F J)
  let sx := eval (fun i => R (fun _ => w i) contDiffAt_const) (homogeneousComponent k S)
  refine ⟨sx.val,sx.property,?_⟩
  filter_upwards [hPos,hProfiles,hEval] with δ hB hF hTargets
  have hE : (E δ).comp F = parameterTraceEvaluation δ₀ δ (0 : AddCircle T) := rfl
  have hSC (f : ℝ → ℝ → ℝ) (hf : f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ))) :
      MvPolynomial.map (E δ) (derivJet f hf) =
        MvPolynomial.map Complex.ofRealHom (fluxDerivativeDiskJet (f δ) (B₀ δ) a) := by
    rw [fluxDerivativeDiskJet_eq_scaledCoefficients hB ha (hF f hf)]
    simp [derivJet,E,R,D₂,D₄,q,radiusSquaredPolynomial,uPoly,vPoly,div_eq_mul_inv]
  have hS : MvPolynomial.map (E δ) S = MvPolynomial.map Complex.ofRealHom (source δ) := by
    change MvPolynomial.map (E δ)
      (0 - G' - (MvPolynomial.map F W + C N')*I' - P'*(C invB*MvPolynomial.map F J)) = _
    simp only [map_sub,map_zero,map_mul,map_add,map_C,MvPolynomial.map_map,hE,hTargets.1,hTargets.2,
      G',I',P',hSC,E,R,invB,N',source,magneticPressureSourceTargetJet,
      Complex.ofRealHom_eq_coe,Complex.ofReal_inv]
    rfl
  change E δ sx = _
  rw [MvPolynomial.map_eval,map_pressureHomogeneous,hS,← map_pressureHomogeneous]
  exact (MvPolynomial.map_eval Complex.ofRealHom w (homogeneousComponent k (source δ))).symm

/-- This is the weak magnetic differential row at all three retained
radial orders, in parameter orders zero, one and two. The angular
coefficient traces must represent the genuine radial Taylor coefficients
of the undifferentiated radial covector and the remaining residual. The
toroidal derivative is taken weakly and never consumes a third spatial
derivative of the radial covector. -/
theorem actualWeakPressureRay_parameterVariations
    {T : ℝ} [Fact (0 < T)] {δ₀ : ℝ}
    {B chart : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ : ℝ → ℝ} {N : ℝ}
    {strength : ℝ → Transverse → ℝ}
    {βTrace βthetaTrace : ℝ → Transverse → C(AddCircle T,ℂ)}
    {sourceJet : ℝ → DiskPolynomial ℝ} {ω ω₂ : ℝ → ℝ}
    (m : ℤ) (w : Transverse) (hw : w ≠ 0)
    (βCoeff restCoeff : ℕ → ℝ → C(AddCircle T,ℂ))
    (hReg : ∀ k ≤ 2, ContDiffAt ℝ 2 (βCoeff k) δ₀ ∧ ContDiffAt ℝ 2 (restCoeff k) δ₀)
    (hActual : ∀ᶠ δ in 𝓝 δ₀, ∀ k ≤ 2,
      βCoeff k δ = (k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => βTrace δ (r • w)) 0 ∧
      restCoeff k δ = pitchPoloidalCoefficients (βTrace δ) w (ω δ) k +
        ContinuousMap.const (AddCircle T) (eval w (homogeneousComponent k (sourceJet δ)) : ℂ))
    (hβ : ∀ᶠ δ in 𝓝 δ₀, ContDiffAt ℝ 2 (βTrace δ) 0)
    (hTrace : ∀ᶠ δ in 𝓝 δ₀, ∀ᶠ y : Transverse in 𝓝 (0 : Transverse), ∀ t : ℝ,
      βTrace δ y (t : AddCircle T) = (β δ (transverseSlice t y) : ℂ))
    (hTheta : ∀ᶠ δ in 𝓝 δ₀, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      βthetaTrace δ (r • w) (t : AddCircle T) =
        (fderiv ℝ (β δ) (transverseSlice t (r • w)) basisPhi : ℂ))
    (hPitch : ∀ᶠ δ in 𝓝 δ₀,
      DiskPeano 2 (fun y => ι δ (B₀ δ*diskRadiusSquared y/2) - N)
        (C (ω δ) + C (ω₂ δ)*radiusSquaredPolynomial))
    (hSource : ∀ᶠ δ in 𝓝 δ₀,
      PeanoJet 2 (magneticPressureSource (B₀ δ) (ι δ) (I δ) (G δ) (P δ) (strength δ)) (sourceJet δ))
    (hTube : ∀ᶠ δ in 𝓝 δ₀, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      b δ (transverseSlice t (r • w)) = strength δ (r • w) ∧
        ∃ χ ρ, BoozerEquilibriumAt (B δ) (chart δ) (p δ) (b δ) (β δ) χ ρ
          (ι δ) (I δ) (G δ) (P δ) (transverseSlice t (r • w)) (B₀ δ) N) :
    ∀ k ≤ 2,
      let d := (2*Real.pi*Complex.I*m/T : ℂ)
      let u := uniformParameterAmplitude (βCoeff k) δ₀
      let v := uniformParameterAmplitude (restCoeff k) δ₀
      d*fourierCoefficientCLM m u.constant + fourierCoefficientCLM m v.constant = 0 ∧
      d*fourierCoefficientCLM m u.linear + fourierCoefficientCLM m v.linear = 0 ∧
      d*fourierCoefficientCLM m u.quadratic + fourierCoefficientCLM m v.quadratic = 0 := by
  intro k hk
  apply uniformParameterAmplitude_testedPressureCoefficient m _ (βCoeff k) (restCoeff k)
    (hReg k hk).1 (hReg k hk).2
  filter_upwards [hActual,hβ,hTrace,hTheta,hPitch,hSource,hTube] with δ hδ hB hTr hTh hP hS hT
  rw [(hδ k hk).1,(hδ k hk).2]
  exact boozerPressureRay_allModes m w hw (ω δ) (ω₂ δ) hB hTr hTh hP hS hT k hk

/-- With the actual pitch and Jacobian targets of the geometric rows, a
regular compact Boozer family provides the two parameter variations of
the weak magnetic pressure row on every nonzero radial ray and every
toroidal Fourier mode. No parameter regularity of the toroidal
derivative of the quadratic radial jet is needed. -/
theorem compactFamily_weakPressureRay_parameterVariations
    {T : ℝ} [Fact (0 < T)] {δ₀ N a : ℝ} (ha : 0 < a)
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {V : Set Transverse}
    (hs : IsOpen s) (hδ₀ : δ₀ ∈ s) (hV : IsOpen V) (hV₀ : 0 ∈ V)
    {B chart : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ : ℝ → ℝ}
    (hβ : CompactSpatialDerivativeTraces K s 2 β)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPerGerm : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => β δ (T • basisPhi + z)) =ᶠ[𝓝 (transverseSlice t 0)] β δ)
    (hβTube : ∀ δ ∈ s, ∀ u ∈ V, ∀ t, ContDiffAt ℝ 2 (β δ) (transverseSlice t u))
    (hβPer : ∀ δ ∈ s, ∀ u ∈ V, Function.Periodic (fun t => β δ (transverseSlice t u)) T)
    (hB₀ : ContDiffAt ℝ 2 B₀ δ₀) (hPos : ∀ δ ∈ s, 0 < B₀ δ)
    (hω : ContDiffOn ℝ 2 (fun δ => ι δ 0-N) s)
    (hι : ∀ δ ∈ s, ContDiffOn ℝ 1 (ι δ) (Icc 0 (B₀ δ*a/2)))
    (hProfiles : ∀ δ ∈ s,
      ∀ f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ)), ContDiffOn ℝ 2 (f δ) (Icc 0 (B₀ δ*a/2)))
    (hD₂ : ∀ f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 1 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0) δ₀)
    (hD₄ : ∀ f ∈ ({I,G,P} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 2 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0/2) δ₀)
    (hX : ∀ δ ∈ s, ContDiffAt ℝ 2 (chart δ) (transverseSlice 0 0))
    (hB : ∀ δ ∈ s, ContinuousAt (B δ) (chart δ (transverseSlice 0 0)))
    (hb₀ : ∀ δ ∈ s, b δ (transverseSlice 0 0) ≠ 0)
    (hb : ∀ δ ∈ s, ContDiffAt ℝ 3 (b δ) (transverseSlice 0 0))
    (hTube : ∀ δ ∈ s, ∀ u ∈ V, u ≠ 0 → ∀ t : ℝ,
      b δ (transverseSlice t u) = b δ (transverseSlice 0 u) ∧
        ∃ χ ρ, BoozerEquilibriumAt (B δ) (chart δ) (p δ) (b δ) (β δ) χ ρ
          (ι δ) (I δ) (G δ) (P δ) (transverseSlice t u) (B₀ δ) N)
    (W J : DiskPolynomial (uniformTraceFunctions (X := AddCircle T) δ₀))
    (hEval : ∀ δ ∈ s,
      let E := parameterTraceEvaluation δ₀ δ (0 : AddCircle T)
      MvPolynomial.map E W = MvPolynomial.map Complex.ofRealHom (boozerPitchTaylor (ι δ) (B₀ δ) N a) ∧
      MvPolynomial.map E J = MvPolynomial.map Complex.ofRealHom
        (boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) 0 a 0))
    (w : Transverse) (hw : w ≠ 0) :
    let source δ := magneticPressureSourceTargetJet (ι δ) (I δ) (G δ) (P δ) (β δ) (b δ)
      (B₀ δ) N 0 a
    ∃ A : ℝ → Transverse → C(AddCircle T,ℂ),
    ∃ βCoeff restCoeff : ℕ → ℝ → C(AddCircle T,ℂ),
      (∀ᶠ δ in 𝓝 δ₀, ContDiffAt ℝ 2 (A δ) 0 ∧
        ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
          A δ u (t : AddCircle T) = (β δ (transverseSlice t u) : ℂ)) ∧
      (∀ k ≤ 2, ContDiffAt ℝ 2 (βCoeff k) δ₀ ∧ ContDiffAt ℝ 2 (restCoeff k) δ₀) ∧
      (∀ k ≤ 2, ∀ᶠ δ in 𝓝 δ₀,
        βCoeff k δ = (k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => A δ (r • w)) 0 ∧
        restCoeff k δ = pitchPoloidalCoefficients (A δ) w (ι δ 0-N) k +
          ContinuousMap.const _ (eval w (homogeneousComponent k (source δ)) : ℂ)) ∧
      ∀ m : ℤ, ∀ k ≤ 2,
        let d := (2*Real.pi*Complex.I*m/T : ℂ)
        let u := uniformParameterAmplitude (βCoeff k) δ₀
        let v := uniformParameterAmplitude (restCoeff k) δ₀
        d*fourierCoefficientCLM m u.constant + fourierCoefficientCLM m v.constant = 0 ∧
        d*fourierCoefficientCLM m u.linear + fourierCoefficientCLM m v.linear = 0 ∧
        d*fourierCoefficientCLM m u.quadratic + fourierCoefficientCLM m v.quadratic = 0 := by
  classical
  intro source
  have hNear : ∀ᶠ δ in 𝓝 δ₀, δ ∈ s := hs.mem_nhds hδ₀
  have hNearV : ∀ᶠ u in 𝓝 (0 : Transverse), u ∈ V := hV.mem_nhds hV₀
  have hRay (v : Transverse) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r • v ∈ V := by
    have h : ContinuousAt (fun r : ℝ => r • v) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have ht := h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    exact ht.eventually (by simpa only [zero_smul] using hNearV)
  have hI₀ (δ : ℝ) (hδ : δ ∈ s) : I δ 0 = 0 := by
    have he (r : ℝ) : transverseSlice 0 (r • transverseBasis 0) = radialCoordinateTrace 0 r := by
      rw [transverseSlice_coordinates]
      simp [radialCoordinateTrace,transverseBasis]
    have hBase : transverseSlice 0 0 = radialCoordinateTrace 0 0 := by
      simpa only [zero_smul] using he 0
    have hn : (transverseBasis 0 : Transverse) ≠ 0 := by
      intro hz
      have h := congrFun hz (0 : Fin 2)
      simp [transverseBasis] at h
    have hp : 0 < B₀ δ := hPos δ hδ
    apply axisCurrent_eq_zero_of_mhd_ray (B₀ δ) N 0 (B₀ δ*a/2) hp (by positivity)
      (hBase ▸ hB δ hδ) (hBase ▸ hX δ hδ) (hProfiles δ hδ I (by simp)).continuousOn
    filter_upwards [hRay (transverseBasis 0), self_mem_nhdsWithin] with r hr hpos
    exact he r ▸ (hTube δ hδ _ hr (smul_ne_zero (show 0 < r from hpos).ne' hn) 0).2
  have hTraces (δ : ℝ) : ∃ A D : Transverse → C(AddCircle T,ℂ), δ ∈ s →
      ContDiffOn ℝ 2 A V ∧
      (∀ u ∈ V, ∀ t : ℝ, A u (t : AddCircle T) = (β δ (transverseSlice t u) : ℂ)) ∧
      (∀ u ∈ V, ∀ t : ℝ, D u (t : AddCircle T) =
        (fderiv ℝ (β δ) (transverseSlice t u) basisPhi : ℂ)) := by
    by_cases hδ : δ ∈ s
    · obtain ⟨A,D,hA,hE,hD⟩ := betaDiskTraces_of_local_C2 hV (hβTube δ hδ) (hβPer δ hδ)
      exact ⟨A,D,fun _ => ⟨hA,hE,hD⟩⟩
    · exact ⟨0,0,fun h => (hδ h).elim⟩
  choose A D hAD using hTraces
  have hA (δ : ℝ) (hδ : δ ∈ s) : ContDiffAt ℝ 2 (A δ) 0 :=
    (hAD δ hδ).1.contDiffAt hNearV
  have hTrace (δ : ℝ) (hδ : δ ∈ s) : ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
      A δ u (t : AddCircle T) = (β δ (transverseSlice t u) : ℂ) :=
    hNearV.mono fun u hu => (hAD δ hδ).2.1 u hu
  let ω := fun δ => ι δ 0-N
  let ω₂ := fun δ => iteratedDerivWithin 1 (fun q => ι δ (B₀ δ*q/2)-N) (Icc 0 a) 0
  have hCoeff (k : ℕ) : ∃ bₖ rₖ : ℝ → C(AddCircle T,ℂ), k ≤ 2 →
      (ContDiffAt ℝ 2 bₖ δ₀ ∧ ContDiffAt ℝ 2 rₖ δ₀) ∧
      ∀ᶠ δ in 𝓝 δ₀,
        bₖ δ = (k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => A δ (r • w)) 0 ∧
        rₖ δ = pitchPoloidalCoefficients (A δ) w (ω δ) k +
          ContinuousMap.const _ (eval w (homogeneousComponent k (source δ)) : ℂ) := by
    by_cases hk : k ≤ 2
    · obtain ⟨bₖ,pₖ,hbₖ,hpₖ,he⟩ := betaPressureRayCoefficients_of_compactFamily hβ hK hPerGerm
        (fun δ hδ t => hβTube δ hδ 0 hV₀ t) hA hTrace hω w k hk
      obtain ⟨sₖ,hsₖ,hsActual⟩ := magneticPressureSourceRayCoefficients_of_uniformTargets ha ι I G P β b
        B₀ hB₀ (hNear.mono hPos) (hNear.mono hProfiles) hD₂ hD₄ W J (hNear.mono hEval) w k
      let L : ℂ →L[ℝ] C(AddCircle T,ℂ) := ContinuousLinearMap.const ℝ (AddCircle T)
      refine ⟨bₖ,fun δ => pₖ δ + L (sₖ δ), fun _ => ⟨⟨hbₖ.contDiffAt hNear,
        (hpₖ.contDiffAt hNear).add (L.contDiff.contDiffAt.comp δ₀ hsₖ)⟩,?_⟩⟩
      filter_upwards [hNear,hsActual] with δ hδ hsδ
      exact ⟨(he δ hδ).1,congrArg₂ (· + ·) (he δ hδ).2 (congrArg L hsδ)⟩
    · exact ⟨0,0,fun h => (hk h).elim⟩
  choose βCoeff restCoeff hC using hCoeff
  refine ⟨A,βCoeff,restCoeff,hNear.mono (fun δ hδ => ⟨hA δ hδ,hTrace δ hδ⟩),
    fun k hk => (hC k hk).1,fun k hk => (hC k hk).2,fun m => ?_⟩
  apply actualWeakPressureRay_parameterVariations (βTrace := A) (βthetaTrace := D)
    (B := B) (chart := chart) (p := p) (b := b) (β := β) (ι := ι) (I := I) (G := G) (P := P)
    (B₀ := B₀) (N := N) (ω := ω) (ω₂ := ω₂) (sourceJet := source)
    (strength := fun δ => b δ ∘ transverseSlice 0) m w hw βCoeff restCoeff
    (fun k hk => (hC k hk).1)
  · have h := (Filter.eventually_all_finset (Finset.range 3)).mpr
        (fun k hk => (hC k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).2)
    exact h.mono fun δ hδ k hk => hδ k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · exact hNear.mono hA
  · exact hNear.mono hTrace
  · exact hNear.mono fun δ hδ => (hRay w).mono (fun r hr => (hAD δ hδ).2.2 (r • w) hr)
  · exact hNear.mono fun δ hδ => by
      have h := boozerPitchTaylor_peano (B₀ δ) N a (hPos δ hδ) ha (hι δ hδ)
      simpa only [boozerPitchTaylor,Function.comp_apply,mul_zero,zero_div,ω,ω₂] using h
  · exact hNear.mono fun δ hδ => magneticPressureSource_peano_of_geometricTargets
      (hPos δ hδ) ha (hι δ hδ) (hProfiles δ hδ I (by simp)) (hProfiles δ hδ G (by simp))
      (hProfiles δ hδ P (by simp)) (hI₀ δ hδ) (hb₀ δ hδ) (hβTube δ hδ 0 hV₀ 0) (hb δ hδ)
  · refine hNear.mono (fun δ hδ => ?_)
    filter_upwards [hRay w,self_mem_nhdsWithin] with r hr hp t
    exact hTube δ hδ (r • w) hr (smul_ne_zero (show 0 < r from hp).ne' hw) t

end GarrenBoozer.NearAxis
