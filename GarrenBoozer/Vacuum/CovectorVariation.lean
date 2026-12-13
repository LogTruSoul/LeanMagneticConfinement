import GarrenBoozer.Vacuum.PeriodicTraceRegularity

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry Matrix NearAxis AddCircle

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The two geometric terms in the parameter derivative of the covariant
pullback at the reference chart. One comes from transport through the
reference magnetic field, the other from the changing chart differential. -/
noncomputable def covectorChartVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ × Vec3 ℝ → Vec3 ℝ) (X : ℝ × E → Vec3 ℝ) (p : E) (v : E) : ℝ :=
  let X₀ := fun w => X (0,w)
  let B₀ := fun x => B (0,x)
  (fderiv ℝ B₀ (X₀ p) (familyVariation X p)) ⬝ᵥ fderiv ℝ X₀ p v +
    B₀ (X₀ p) ⬝ᵥ fderiv ℝ (familyVariation X) p v

private theorem hasDerivAt_movingField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ × Vec3 ℝ → Vec3 ℝ} {X : ℝ × E → Vec3 ℝ} {p : E}
    (hX : DifferentiableAt ℝ X (0,p)) (hB : DifferentiableAt ℝ B (0,X (0,p))) :
    HasDerivAt (fun δ => B (δ,X (δ,p)))
      (eulerianVariation B (X (0,p)) + fderiv ℝ (fun x => B (0,x)) (X (0,p)) (familyVariation X p)) 0 := by
  have hMove := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_familyVariation hX)
  have h := hB.hasFDerivAt.comp_hasDerivAt 0 hMove
  have hX0 : HasFDerivAt (fun x : Vec3 ℝ => ((0 : ℝ),x))
      (ContinuousLinearMap.inr ℝ ℝ (Vec3 ℝ)) (X (0,p)) :=
    (ContinuousLinearMap.inr ℝ ℝ (Vec3 ℝ)).hasFDerivAt
  have hBase := (hB.hasFDerivAt.comp (X (0,p)) hX0).fderiv
  apply h.congr_deriv
  change fderiv ℝ B (0,X (0,p)) (1,familyVariation X p) = _
  change fderiv ℝ (fun x => B (0,x)) (X (0,p)) = _ at hBase
  rw [hBase,show ((1 : ℝ),familyVariation X p) = (1,0) + (0,familyVariation X p) by simp,
    map_add]
  rfl

/-- Differentiate the actual ungauged covector pullback. No time derivative
of a gauged angular coordinate is needed. -/
theorem hasDerivAt_covectorPullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ × Vec3 ℝ → Vec3 ℝ} {X : ℝ × E → Vec3 ℝ} {p v : E}
    (hX : ContDiffAt ℝ 2 X (0,p)) (hB : DifferentiableAt ℝ B (0,X (0,p))) :
    HasDerivAt (fun δ => B (δ,X (δ,p)) ⬝ᵥ fderiv ℝ (fun w => X (δ,w)) p v)
      (eulerianVariation B (X (0,p)) ⬝ᵥ fderiv ℝ (fun w => X (0,w)) p v +
        covectorChartVariation B X p v) 0 := by
  have hField := hasDerivAt_movingField (hX.differentiableAt (by norm_num)) hB
  have hChart := hasDerivAt_familyDirectionalDerivative hX v
  have hComp (i : Fin 3) :=
    ((hasDerivAt_pi.mp hField i).mul (hasDerivAt_pi.mp hChart i))
  have h := ((hComp 0).add (hComp 1)).add (hComp 2)
  convert h using 1
  · funext δ
    simp only [dotProduct,Fin.sum_univ_three,Pi.add_apply,Pi.mul_apply]
  · simp only [dotProduct,Fin.sum_univ_three,covectorChartVariation,Pi.add_apply]
    ring

/-- An angle-independent ungauged covariant component contributes only
its scalar profile derivative. Thus the nonzero modes of the Eulerian
covector are the negative of the geometric chart-variation modes. -/
theorem eulerianCovector_of_angleIndependent_pullback {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : ℝ × Vec3 ℝ → Vec3 ℝ} {X : ℝ × E → Vec3 ℝ} {p v : E}
    {profile : ℝ → ℝ} (hX : ContDiffAt ℝ 2 X (0,p)) (hB : DifferentiableAt ℝ B (0,X (0,p)))
    (hCov : (fun δ => B (δ,X (δ,p)) ⬝ᵥ fderiv ℝ (fun w => X (δ,w)) p v) =ᶠ[𝓝 0] profile) :
    eulerianVariation B (X (0,p)) ⬝ᵥ fderiv ℝ (fun w => X (0,w)) p v =
      deriv profile 0 - covectorChartVariation B X p v := by
  have h := ((hasDerivAt_covectorPullback hX hB).congr_of_eventuallyEq hCov.symm).deriv
  linarith

/-- The chart correction retains three spatial derivatives from four
spatial derivatives of the reference chart, its variation, and the
reference physical field. -/
theorem covectorChartVariation_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ × Vec3 ℝ → Vec3 ℝ} {X : ℝ × E → Vec3 ℝ} {s : Set E} {u : Set (Vec3 ℝ)}
    (hs : IsOpen s) (hu : IsOpen u) (hMaps : MapsTo (fun w => X (0,w)) s u)
    (hX₀ : ContDiffOn ℝ 4 (fun w => X (0,w)) s) (hX₁ : ContDiffOn ℝ 4 (familyVariation X) s)
    (hB₀ : ContDiffOn ℝ 4 (fun x => B (0,x)) u) (v : E) :
    ContDiffOn ℝ 3 (fun p => covectorChartVariation B X p v) s := by
  have hLe : (3 : WithTop ℕ∞) + 1 ≤ 4 := by norm_num
  have hX₀Deriv := (hX₀.fderiv_of_isOpen hs hLe).clm_apply (g := fun _ => v) contDiffOn_const
  have hX₁Deriv := (hX₁.fderiv_of_isOpen hs hLe).clm_apply (g := fun _ => v) contDiffOn_const
  have hB₀Deriv := ((hB₀.fderiv_of_isOpen hu hLe).comp (hX₀.of_le (by norm_num)) hMaps).clm_apply
    (hX₁.of_le (by norm_num))
  have hB₀X₀ := (hB₀.comp hX₀ hMaps).of_le (show (3 : WithTop ℕ∞) ≤ 4 from by norm_num)
  have hf (V : E → Vec3 ℝ) (hV : ContDiffOn ℝ 3 V s) (i : Fin 3) :
      ContDiffOn ℝ 3 (fun p => V p i) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp_contDiffOn hV
  have h₁ (i : Fin 3) := (hf _ hB₀Deriv i).mul (hf _ hX₀Deriv i)
  have h₂ (i : Fin 3) := (hf _ hB₀X₀ i).mul (hf _ hX₁Deriv i)
  simpa only [covectorChartVariation,dotProduct,Fin.sum_univ_three,Function.comp_apply] using
    (((h₁ 0).add (h₁ 1)).add (h₁ 2)).add (((h₂ 0).add (h₂ 1)).add (h₂ 2))

/-- Split a periodic Eulerian covector trace into its angle-independent
profile variation and its jointly regular geometric correction. -/
theorem covectorTrace_split_of_ungaugedCovector
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} (A : Fin 3 → Transverse → ToroidalTrace)
    {s : Set Transverse} {chartRegion physicalRegion : Set (Vec3 ℝ)}
    (hs : IsOpen s) (hc : IsOpen chartRegion) (hu : IsOpen physicalRegion)
    (hMaps : MapsTo (fun a => X (0,a)) chartRegion physicalRegion)
    (hCoordinates : ∀ w ∈ s, ∀ t : ℝ, transverseSlice t w ∈ chartRegion)
    (hReferenceChart : EqOn (fun a => X (0,a)) centeredCylindricalChart chartRegion)
    (hX₀ : ContDiffOn ℝ 4 (fun a => X (0,a)) chartRegion)
    (hX₁ : ContDiffOn ℝ 4 (familyVariation X) chartRegion)
    (hB₀ : ContDiffOn ℝ 4 (fun x => B (0,x)) physicalRegion)
    (hX : ∀ a ∈ chartRegion, ContDiffAt ℝ 2 X (0,a))
    (hB : ∀ w ∈ s, ∀ t : ℝ, DifferentiableAt ℝ B (0,X (0,transverseSlice t w)))
    (profile : Fin 3 → ℝ → Transverse → ℝ)
    (hPullback : ∀ w ∈ s, ∀ (t : ℝ) (i : Fin 3),
      let a := transverseSlice t w
      (fun δ => B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a (Pi.single i 1)) =ᶠ[𝓝 0]
        fun δ => profile i δ w)
    (hLift : ∀ w ∈ s, ∀ (i : Fin 3) (t : ℝ), A i w (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) i (transverseSlice t w) : ℂ))
    (i : Fin 3) :
    ∃ C : Transverse → ToroidalTrace, ContDiffOn ℝ 3 C s ∧
      ∀ w ∈ s, A i w = ContinuousMap.const _ (Complex.ofReal (deriv (fun δ => profile i δ w) 0)) - C w := by
  let F : Transverse × ℝ → ℂ := fun p => Complex.ofReal
    (covectorChartVariation B X (transverseSlice p.2 p.1) (Pi.single i 1))
  let k := fun w => Complex.ofReal (deriv (fun δ => profile i δ w) 0)
  have hDecomp (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      A i w (t : AddCircle (2*Real.pi)) = k w - F (w,t) := by
    let a := transverseSlice t w
    have ha : a ∈ chartRegion := hCoordinates w hw t
    have hRef : (fun p => X (0,p)) =ᶠ[𝓝 a] centeredCylindricalChart :=
      (show ∀ᶠ p in 𝓝 a, p ∈ chartRegion from hc.mem_nhds ha).mono (fun p hp => hReferenceChart hp)
    have h := eulerianCovector_of_angleIndependent_pullback (hX a ha) (hB w hw t) (hPullback w hw t i)
    rw [hLift w hw i t]
    change Complex.ofReal (eulerianVariation B (centeredCylindricalChart a) ⬝ᵥ
      fderiv ℝ centeredCylindricalChart a (Pi.single i 1)) = _
    rw [← hReferenceChart ha,← hRef.fderiv_eq,h]
    exact Complex.ofReal_sub _ _
  have hF : ContDiffOn ℝ 3 F (s ×ˢ univ) := by
    have hS : ContDiff ℝ 3 (fun p : Transverse × ℝ => transverseSlice p.2 p.1) := by
      simp only [transverseSlice_coordinates]
      rw [contDiff_pi]
      intro j
      fin_cases j
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.comp contDiff_fst
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.comp contDiff_fst
      · exact contDiff_snd
    have hF₀ := covectorChartVariation_regular hc hu hMaps hX₀ hX₁ hB₀ (Pi.single i 1)
    have hMap : MapsTo (fun p : Transverse × ℝ => transverseSlice p.2 p.1)
        (s ×ˢ univ) chartRegion := fun p hp => hCoordinates p.1 hp.1 p.2
    have hF₁ := hF₀.comp hS.contDiffOn hMap
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hF₁
  have hEx (w : s) : ∃ C : ToroidalTrace, ∀ t : ℝ, C (t : AddCircle (2*Real.pi)) = F (w,t) := by
    apply continuousTrace_of_periodic (by positivity)
    · exact hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨w.2,mem_univ _⟩)
    · intro t
      have h := hDecomp w w.2 (t+2*Real.pi)
      rw [AddCircle.coe_add_period,hDecomp w w.2 t] at h
      exact (sub_right_inj.mp h).symm
  classical
  choose correction hCorrection using hEx
  let C : Transverse → ToroidalTrace := fun w => if hw : w ∈ s then correction ⟨w,hw⟩ else 0
  have hC (w : Transverse) (hw : w ∈ s) (t : ℝ) : C w (t : AddCircle (2*Real.pi)) = F (w,t) := by
    simpa only [C,dite_eq_left hw] using hCorrection ⟨w,hw⟩ t
  refine ⟨C,contDiffOn_periodicTrace hs (n := 3) hF hC,?_⟩
  intro w hw
  ext t
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective t
  exact (hDecomp w hw t).trans (by rw [ContinuousMap.sub_apply,hC w hw t]; rfl)

/-- The ungauged vacuum pullback yields third-order meridional regularity
of the nonzero Eulerian covector modes. The angle-independent flux profile
terms may have lower spatial regularity. -/
theorem traceMode_regular_of_ungaugedCovector (m : ℤ) (hm : m ≠ 0)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} (A : Fin 3 → Transverse → ToroidalTrace)
    {s : Set Transverse} {chartRegion physicalRegion : Set (Vec3 ℝ)}
    (hs : IsOpen s) (h0 : 0 ∈ s) (hc : IsOpen chartRegion) (hu : IsOpen physicalRegion)
    (hMaps : MapsTo (fun a => X (0,a)) chartRegion physicalRegion)
    (hCoordinates : ∀ w ∈ s, ∀ t : ℝ, transverseSlice t w ∈ chartRegion)
    (hReferenceChart : EqOn (fun a => X (0,a)) centeredCylindricalChart chartRegion)
    (hX₀ : ContDiffOn ℝ 4 (fun a => X (0,a)) chartRegion)
    (hX₁ : ContDiffOn ℝ 4 (familyVariation X) chartRegion)
    (hB₀ : ContDiffOn ℝ 4 (fun x => B (0,x)) physicalRegion)
    (hX : ∀ a ∈ chartRegion, ContDiffAt ℝ 2 X (0,a))
    (hB : ∀ w ∈ s, ∀ t : ℝ, DifferentiableAt ℝ B (0,X (0,transverseSlice t w)))
    (profile : Fin 3 → ℝ → Transverse → ℝ)
    (hPullback : ∀ w ∈ s, ∀ (t : ℝ) (i : Fin 3),
      let a := transverseSlice t w
      (fun δ => B (δ,X (δ,a)) ⬝ᵥ fderiv ℝ (fun p => X (δ,p)) a (Pi.single i 1)) =ᶠ[𝓝 0]
        fun δ => profile i δ w)
    (hLift : ∀ w ∈ s, ∀ (i : Fin 3) (t : ℝ), A i w (t : AddCircle (2*Real.pi)) =
        (cylindricalCovectorComponent (eulerianVariation B) i (transverseSlice t w) : ℂ))
    (i : Fin 3) : ContDiffAt ℝ 3 (traceMode m (A i)) 0 := by
  obtain ⟨C,hC,hSplit⟩ := covectorTrace_split_of_ungaugedCovector A hs hc hu hMaps hCoordinates
    hReferenceChart hX₀ hX₁ hB₀ hX hB profile hPullback hLift i
  let k := fun w => Complex.ofReal (deriv (fun δ => profile i δ w) 0)
  have hCS := hC.contDiffAt (hs.mem_nhds h0)
  have hFourier : traceMode m (A i) =ᶠ[𝓝 0] fun w => -traceMode m C w := by
    filter_upwards [show ∀ᶠ w in 𝓝 0, w ∈ s from hs.mem_nhds h0] with w hw
    let ck : ToroidalTrace := ContinuousMap.const _ (k w)
    have hE : A i w = ck - C w := hSplit w hw
    have hK : fourierCoefficientCLM m ck = 0 := by
      rw [fourierCoefficientCLM_apply]
      change fourierCoeff (fun _ : AddCircle (2*Real.pi) => k w) m = 0
      rw [fourierCoeff_const]
      simp [hm]
    change fourierCoefficientCLM m (A i w) = -fourierCoefficientCLM m (C w)
    rw [hE,map_sub,hK,zero_sub]
  exact ((traceMode_smooth m hCS).neg).congr_of_eventuallyEq hFourier

/-- When the flux profile's first variation is differentiable in the
meridional labels, the complete Eulerian covector traces are differentiable
in the uniform norm. -/
theorem differentiableOn_covectorTrace_of_split
    {A C : Transverse → ToroidalTrace} {profile : Transverse → ℝ} {s : Set Transverse}
    (hP : DifferentiableOn ℝ profile s) (hC : ContDiffOn ℝ 3 C s)
    (hSplit : ∀ w ∈ s, A w = ContinuousMap.const _ (Complex.ofReal (profile w)) - C w) :
    DifferentiableOn ℝ A s := by
  let L : ℂ →L[ℝ] ToroidalTrace :=
    ({ toFun := ContinuousMap.const _
       map_add' := fun _ _ => by ext t; rfl
       map_smul' := fun _ _ => by ext t; rfl } : ℂ →ₗ[ℝ] ToroidalTrace).mkContinuous 1 (by
        intro c
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg c)).mpr (fun _ => le_rfl))
  have hReg : DifferentiableOn ℝ (fun w => L (Complex.ofReal (profile w)) - C w) s :=
    (L.differentiable.comp_differentiableOn (Complex.ofRealCLM.differentiable.comp_differentiableOn hP)).sub
      (hC.differentiableOn (by norm_num))
  exact hReg.congr hSplit

end GarrenBoozer.Vacuum
