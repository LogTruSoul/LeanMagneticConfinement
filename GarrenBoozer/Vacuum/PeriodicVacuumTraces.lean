import GarrenBoozer.Vacuum.FixedLabelTransport

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry Matrix AddCircle NearAxis

/-- The parameter variation inherits angular periodicity from a family
whose angular slices are periodic near the reference parameter. -/
theorem familyVariation_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {P : ℝ} (hf : ∀ t, DifferentiableAt ℝ f (0,t))
    (hP : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => f (δ,t)) P) :
    Function.Periodic (familyVariation f) P := by
  intro t
  have he : (fun δ => f (δ,t+P)) =ᶠ[𝓝 0] fun δ => f (δ,t) := hP.mono (fun _ hp => hp t)
  exact ((hasDerivAt_familyVariation (hf (t+P))).congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_familyVariation (hf t))

/-- Descend a continuous periodic real lift to its circle trace. -/
theorem continuousTrace_of_periodic {F : Type*} [TopologicalSpace F] {f : ℝ → F}
    {P : ℝ} (hp : 0 < P) (hF : Continuous f) (hP : Function.Periodic f P) :
    ∃ A : C(AddCircle P,F), ∀ t : ℝ, A (t : AddCircle P) = f t := by
  let : Fact (0 < P) := ⟨hp⟩
  refine ⟨⟨liftIco P 0 f,liftIco_zero_continuous (by simpa only [zero_add] using (hP 0).symm)
    hF.continuousOn⟩,?_⟩
  intro t
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hp t 0
  have hRep : ((t-k • P : ℝ) : AddCircle P) = (t : AddCircle P) := by
    rw [AddCircle.coe_sub,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero,sub_zero]
  change liftIco P 0 f (t : AddCircle P) = f t
  rw [← hRep,liftIco_coe_apply hk,hP.sub_zsmul_eq]

/-- The actual first variation of a periodic `C²` family admits a
continuous angular Fourier trace. -/
theorem continuousVariationTrace_of_periodic {f : ℝ × ℝ → ℝ} {P : ℝ} (hp : 0 < P)
    (hF : ∀ t, ContDiffAt ℝ 2 f (0,t))
    (hP : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => f (δ,t)) P) :
    ∃ A : C(AddCircle P,ℂ), ∀ t : ℝ, A (t : AddCircle P) = Complex.ofReal (familyVariation f t) := by
  have hD : Differentiable ℝ (familyVariation f) := fun t => familyVariation_differentiable (hF t)
  have hPer := familyVariation_periodic (fun t => (hF t).differentiableAt (by norm_num)) hP
  exact continuousTrace_of_periodic hp (Complex.continuous_ofReal.comp hD.continuous)
    (fun t => congrArg Complex.ofReal (hPer t))

/-- The Euclidean-strength variation along the actual periodic chart has a
continuous trace, provided the reference field has strictly positive norm. -/
theorem measuredStrengthTrace_of_periodic {B : ℝ × Vec3 ℝ → Vec3 ℝ} {R Z : ℝ × ℝ → ℝ}
    (hB : ∀ t, ContDiffAt ℝ 2 B (0,circularLinePosition R Z 0 t))
    (hR : ∀ t, ContDiffAt ℝ 2 R (0,t)) (hZ : ∀ t, ContDiffAt ℝ 2 Z (0,t))
    (hNorm : ∀ t, B (0,circularLinePosition R Z 0 t) ⬝ᵥ B (0,circularLinePosition R Z 0 t) ≠ 0)
    (hRperiod : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => R (δ,t)) (2*Real.pi))
    (hZperiod : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => Z (δ,t)) (2*Real.pi)) :
    ∃ S : ToroidalTrace, ∀ t : ℝ, S (t : AddCircle (2*Real.pi)) =
      Complex.ofReal (deriv (fun δ => measuredLineStrength B R Z δ t) 0) := by
  let strength : ℝ × ℝ → ℝ := fun p => measuredLineStrength B R Z p.1 p.2
  let field : ℝ × ℝ → Vec3 ℝ := fun p => B (p.1,circularLinePosition R Z p.1 p.2)
  have hSmooth (t : ℝ) : ContDiffAt ℝ 2 strength (0,t) := by
    have hPath : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => circularLinePosition R Z p.1 p.2) (0,t) := by
      rw [contDiffAt_pi]
      intro i
      have hr := hR t
      have hz := hZ t
      fin_cases i <;> simp [circularLinePosition,circleRadial,basisPhi,smul_eq_mul] <;> fun_prop
    have hComp : ContDiffAt ℝ 2 field (0,t) :=
      (hB t).comp (0,t) (contDiff_fst.contDiffAt.prodMk hPath)
    have hF (i : Fin 3) := contDiffAt_pi.mp hComp i
    have hSq : ContDiffAt ℝ 2 (fun p => field p ⬝ᵥ field p) (0,t) := by
      simp only [dotProduct,Fin.sum_univ_three]
      fun_prop
    exact hSq.sqrt (hNorm t)
  have hPeriodic : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => strength (δ,t)) (2*Real.pi) := by
    filter_upwards [hRperiod,hZperiod] with δ hRp hZp t
    have hCircle : circleRadial (t+2*Real.pi) = circleRadial t := by
      ext i
      fin_cases i <;> simp [circleRadial,Real.cos_add_two_pi,Real.sin_add_two_pi]
    have hPos : circularLinePosition R Z δ (t+2*Real.pi) = circularLinePosition R Z δ t := by
      simp only [circularLinePosition,hRp t,hZp t,hCircle]
    simp only [strength,measuredLineStrength,hPos]
  obtain ⟨S,hS⟩ := continuousVariationTrace_of_periodic (by positivity : 0 < 2 * Real.pi) hSmooth hPeriodic
  refine ⟨S,?_⟩
  intro t
  rw [hS t]
  exact congrArg Complex.ofReal
    (hasDerivAt_familyVariation ((hSmooth t).differentiableAt (by norm_num))).deriv.symm

/-- All three traces associated with periodic geometric-angle labels arise
from their actual finite first variations. The toroidal reference field
ensures that the Euclidean norm can be differentiated. -/
theorem periodicLabelTraces_of_toroidal_reference {B : ℝ × Vec3 ℝ → Vec3 ℝ}
    {R Z : ℝ × ℝ → ℝ} (hB : ∀ t, ContDiffAt ℝ 2 B (0,circularLinePosition R Z 0 t))
    (hR : ∀ t, ContDiffAt ℝ 2 R (0,t)) (hZ : ∀ t, ContDiffAt ℝ 2 Z (0,t))
    (hRadius : ∀ t, R (0,t) ≠ 0)
    (hRef : ∀ t, B (0,circularLinePosition R Z 0 t) = (R (0,t))⁻¹ • circleTangent t)
    (hRperiod : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => R (δ,t)) (2*Real.pi))
    (hZperiod : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => Z (δ,t)) (2*Real.pi)) :
    ∃ D G S : ToroidalTrace,
      (∀ t : ℝ, D (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation R t)) ∧
      (∀ t : ℝ, G (t : AddCircle (2*Real.pi)) = Complex.ofReal (familyVariation Z t)) ∧
      (∀ t : ℝ, S (t : AddCircle (2*Real.pi)) =
        Complex.ofReal (deriv (fun δ => measuredLineStrength B R Z δ t) 0)) := by
  have hP : 0 < 2*Real.pi := by positivity
  obtain ⟨D,hD⟩ := continuousVariationTrace_of_periodic hP hR hRperiod
  obtain ⟨G,hG⟩ := continuousVariationTrace_of_periodic hP hZ hZperiod
  have hN (t : ℝ) : B (0,circularLinePosition R Z 0 t) ⬝ᵥ B (0,circularLinePosition R Z 0 t) ≠ 0 := by
    have ht : circleTangent t ⬝ᵥ circleTangent t = 1 := by
      simp [circleTangent,dotProduct,Fin.sum_univ_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [hRef,smul_dotProduct,dotProduct_smul,ht,smul_eq_mul,smul_eq_mul,mul_one]
    exact mul_ne_zero (inv_ne_zero (hRadius t)) (inv_ne_zero (hRadius t))
  obtain ⟨S,hS⟩ := measuredStrengthTrace_of_periodic hB hR hZ hN hRperiod hZperiod
  exact ⟨D,G,S,hD,hG,hS⟩

/-- Continuous periodic angular traces of the actual Eulerian field
covectors follow directly from a jointly `C²` vacuum-field family. -/
theorem periodicCovectorTraces_of_eulerianFamily {B : ℝ × Vec3 ℝ → Vec3 ℝ} {w : Transverse}
    (hB : ∀ t, ContDiffAt ℝ 2 B (0,centeredCylindricalChart (transverseSlice t w))) :
    ∃ A : Fin 3 → ToroidalTrace, ∀ (i : Fin 3) (t : ℝ), A i (t : AddCircle (2*Real.pi)) =
      (cylindricalCovectorComponent (eulerianVariation B) i (transverseSlice t w) : ℂ) := by
  let f := fun i t => cylindricalCovectorComponent (eulerianVariation B) i (transverseSlice t w)
  have hDiff (i : Fin 3) : Differentiable ℝ (f i) := by
    intro t
    have ht : DifferentiableAt ℝ (fun s => transverseSlice s w) t := by
      simp only [transverseSlice_coordinates]
      rw [differentiableAt_pi]
      intro j
      fin_cases j
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_id
    change DifferentiableAt ℝ (cylindricalCovectorComponent (eulerianVariation B) i ∘
      (fun s => transverseSlice s w)) t
    exact (cylindricalCovectorComponent_diff (familyVariation_differentiable (hB t)) i).comp t ht
  have hPer (i : Fin 3) : Function.Periodic (f i) (2 * Real.pi) := by
    intro t
    have hPt : centeredCylindricalChart (transverseSlice (t+2*Real.pi) w) =
        centeredCylindricalChart (transverseSlice t w) := by
      simp [transverseSlice_coordinates,centeredCylindricalChart,Real.cos_add_two_pi,Real.sin_add_two_pi]
    let E := eulerianVariation B
    fin_cases i
    · change cylindricalCovectorComponent E 0 (transverseSlice (t+2*Real.pi) w) =
        cylindricalCovectorComponent E 0 (transverseSlice t w)
      rw [(cylindricalCovector_meridional E _).1,(cylindricalCovector_meridional E _).1,hPt]
      simp [transverseSlice_coordinates,circleRadial,Real.cos_add_two_pi,Real.sin_add_two_pi]
    · change cylindricalCovectorComponent E 1 (transverseSlice (t+2*Real.pi) w) =
        cylindricalCovectorComponent E 1 (transverseSlice t w)
      rw [(cylindricalCovector_meridional E _).2,(cylindricalCovector_meridional E _).2,hPt]
    · change cylindricalCovectorComponent E 2 (transverseSlice (t+2*Real.pi) w) =
        cylindricalCovectorComponent E 2 (transverseSlice t w)
      rw [cylindricalCovector_azimuthal,cylindricalCovector_azimuthal,hPt]
      simp [transverseSlice_coordinates,circleTangent,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hTrace (i : Fin 3) : ∃ T : ToroidalTrace, ∀ t : ℝ,
      T (t : AddCircle (2*Real.pi)) = (f i t : ℂ) :=
    continuousTrace_of_periodic (by positivity) (Complex.continuous_ofReal.comp (hDiff i).continuous)
      (fun t => congrArg Complex.ofReal (hPer i t))
  choose A hA using hTrace
  exact ⟨A,hA⟩

end GarrenBoozer.Vacuum
