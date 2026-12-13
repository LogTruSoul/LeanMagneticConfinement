import GarrenBoozer.Vacuum.FiniteQARigidity
import GarrenBoozer.Vacuum.NormalizeBoozerCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open Filter Topology Set MeasureTheory AddCircle

namespace GarrenBoozer.Vacuum

open Geometry NearAxis

/-- The Haar Fourier coefficient of a translated continuous trace. -/
theorem fourierCoeff_translate {period : ℝ} [Fact (0 < period)]
    (A : AddCircle period → ℂ) (m : ℤ) (t : AddCircle period) :
    fourierCoeff (fun θ => A (θ+t)) m = fourier m t * fourierCoeff A m := by
  have hCharacter (n : ℤ) (a b : AddCircle period) : fourier n (a+b) = fourier n a * fourier n b := by
    simp only [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]
  have hInv : fourier m t * fourier (-m) t = 1 := by
    rw [← fourier_add,add_neg_cancel,fourier_zero]
  unfold fourierCoeff
  rw [← integral_add_right_eq_self (fun a : AddCircle period => fourier (-m) a • A a) t,← integral_const_mul]
  congr 1
  funext θ
  rw [hCharacter]
  simp only [smul_eq_mul]
  calc
    _ = (fourier m t * fourier (-m) t) * (fourier (-m) θ * A (θ+t)) := by rw [hInv,one_mul]
    _ = _ := by ring

/-- Translating the real angular coordinate only contributes the usual
mode phase factor to the normalized geometric Fourier coefficient. -/
theorem geometricAngularMode_translate {f : ℝ → ℝ} (hC : Continuous f)
    (hP : Function.Periodic f (2*Real.pi)) (m : ℤ) (t : ℝ) :
    geometricAngularMode m (fun θ => f (θ+t)) =
      fourier m (t : AddCircle (2*Real.pi)) * geometricAngularMode m f := by
  let : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  obtain ⟨A,hA⟩ := continuousTrace_of_periodic (by positivity : 0 < 2*Real.pi)
    (Complex.continuous_ofReal.comp hC) (fun s => congrArg Complex.ofReal (hP s))
  let shift : ToroidalTrace := A.comp ⟨fun θ => θ+(t : AddCircle (2*Real.pi)),continuous_id.add continuous_const⟩
  have hShift (s : ℝ) : shift (s : AddCircle (2*Real.pi)) = Complex.ofReal (f (s+t)) := by
    change A ((s : AddCircle (2*Real.pi)) + (t : AddCircle (2*Real.pi))) = _
    rw [← AddCircle.coe_add]
    exact hA (s+t)
  rw [← traceMode_eq_geometricAngularMode m hShift,← traceMode_eq_geometricAngularMode m hA,
    fourierCoefficientCLM_apply,fourierCoefficientCLM_apply]
  exact fourierCoeff_translate A m (t : AddCircle (2*Real.pi))

/-- An original periodic Boozer strength mode follows the precise complex
phase change under the reference coordinate relabeling. -/
theorem fixedBoozerStrengthMode_spatialRelabeling (m : ℤ) {B X : ℝ × Vec3 ℝ → Vec3 ℝ}
    (relabel : Transverse → Transverse) (phase : Transverse → ℝ) (w : Transverse)
    (hF : ∀ t : ℝ, ContDiffAt ℝ 2 (fixedBoozerStrength B X (relabel w)) (0,t))
    (hP : ∀ᶠ δ in 𝓝 0, Function.Periodic (fun t => fixedBoozerStrength B X (relabel w) (δ,t))
      (2*Real.pi)) :
    fixedBoozerStrengthMode m B (spatiallyRelabeledBoozerChart X relabel phase) w =
      fourier m ((-phase (relabel w) : ℝ) : AddCircle (2*Real.pi)) * fixedBoozerStrengthMode m B X (relabel w) := by
  let f := fixedBoozerStrength B X (relabel w)
  let χ := phase (relabel w)
  let translate : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,p.2-χ)
  have hTranslate : ContDiff ℝ 2 translate := by dsimp [translate]; fun_prop
  have hEq : fixedBoozerStrength B (spatiallyRelabeledBoozerChart X relabel phase) w = f ∘ translate := by
    funext p
    simp [fixedBoozerStrength,f,translate,χ,spatiallyRelabeledBoozerChart]
  have hVar (t : ℝ) : familyVariation (fixedBoozerStrength B (spatiallyRelabeledBoozerChart X relabel phase) w) t =
      familyVariation f (t + -χ) := by
    rw [hEq,← sub_eq_add_neg]
    have hB : DifferentiableAt ℝ (f ∘ translate) (0,t) :=
      ((hF (t-χ)).differentiableAt (by norm_num)).comp (0,t) ((hTranslate.differentiable (by norm_num)).differentiableAt)
    have hOld := hasDerivAt_familyVariation ((hF (t-χ)).differentiableAt (by norm_num))
    exact (hasDerivAt_familyVariation hB).unique hOld
  unfold fixedBoozerStrengthMode
  rw [show familyVariation (fixedBoozerStrength B (spatiallyRelabeledBoozerChart X relabel phase) w) =
      fun t => familyVariation f (t + -χ) from funext hVar]
  have hD : Differentiable ℝ (familyVariation f) := fun t => familyVariation_differentiable (hF t)
  have hPer := familyVariation_periodic (fun t => (hF t).differentiableAt (by norm_num)) hP
  exact geometricAngularMode_translate hD.continuous hPer m (-χ)

private theorem iteratedFDeriv_comp_zero_of_outer_zero {f : Transverse → ℂ} {u : Transverse → Transverse}
    {a : Transverse} {n k : ℕ} (hk : k ≤ n) (hf : ContDiffAt ℝ n f (u a)) (hu : ContDiffAt ℝ n u a)
    (hZero : ∀ j ≤ n, iteratedFDeriv ℝ j f (u a) = 0) : iteratedFDeriv ℝ k (f ∘ u) a = 0 := by
  rw [iteratedFDeriv_comp hf hu (by exact_mod_cast hk),FormalMultilinearSeries.taylorComp]
  apply Finset.sum_eq_zero
  intro partition _
  ext v
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  change iteratedFDeriv ℝ partition.length f (u a) _ = 0
  rw [hZero _ (partition.length_le.trans hk)]
  rfl

private theorem iteratedFDeriv_mul_zero_of_right_zero {f g : Transverse → ℂ} {a : Transverse} {n k : ℕ}
    (hk : k ≤ n) (hf : ContDiffAt ℝ n f a) (hg : ContDiffAt ℝ n g a)
    (hZero : ∀ j ≤ n, iteratedFDeriv ℝ j g a = 0) : iteratedFDeriv ℝ k (fun x => f x * g x) a = 0 := by
  obtain ⟨U,hU,hUa,hfU⟩ := hf.contDiffOn' (m := n) le_rfl (by simp)
  obtain ⟨V,hV,hVa,hgV⟩ := hg.contDiffOn' (m := n) le_rfl (by simp)
  let s := U ∩ V
  have hs : IsOpen s := hU.inter hV
  have ha : a ∈ s := ⟨hUa,hVa⟩
  have hF : ContDiffOn ℝ n f s := ((by simpa using hfU : ContDiffOn ℝ n f U)).mono inter_subset_left
  have hG : ContDiffOn ℝ n g s := ((by simpa using hgV : ContDiffOn ℝ n g V)).mono inter_subset_right
  have hBound := norm_iteratedFDerivWithin_mul_le hF hG hs.uniqueDiffOn ha
    (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ n)
  have hTerms (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f s a‖ * ‖iteratedFDerivWithin ℝ (k-i) g s a‖ = 0 := by
    rw [iteratedFDerivWithin_of_isOpen (k-i) hs ha,hZero _ (le_trans (Nat.sub_le _ _) hk),norm_zero,mul_zero]
  rw [Finset.sum_eq_zero hTerms,iteratedFDerivWithin_of_isOpen k hs ha] at hBound
  exact norm_le_zero_iff.mp hBound

private theorem complexDiskTaylor_eq_zero_of_iteratedFDeriv_eq_zero {f : Transverse → ℂ} {n : ℕ}
    (hReg : ContDiffAt ℝ n f 0) (h : ∀ k ≤ n, iteratedFDeriv ℝ k f 0 = 0) : complexDiskTaylor f n = 0 := by
  have hTrace (L : ℂ →L[ℝ] ℝ) : diskTaylor (L ∘ f) n = 0 := by
    unfold diskTaylor
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [L.iteratedFDeriv_comp_left hReg (by exact_mod_cast hk'),h k hk']
    simp [multilinearDiagonalPolynomial]
  change MvPolynomial.map Complex.ofRealHom (diskTaylor (Complex.reCLM ∘ f) n) +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (diskTaylor (Complex.imCLM ∘ f) n) = 0
  rw [hTrace Complex.reCLM,hTrace Complex.imCLM]
  simp

private theorem circlePhase_contDiffAt (m : ℤ) {θ : Transverse → ℝ} {a : Transverse} {n : WithTop ℕ∞}
    (hθ : ContDiffAt ℝ n θ a) :
    ContDiffAt ℝ n (fun w => fourier m (θ w : AddCircle (2*Real.pi))) a := by
  let : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  simp only [fourier_coe_apply]
  have hCast : ContDiffAt ℝ n (fun w => Complex.ofReal (θ w)) a :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp a hθ
  exact ((contDiffAt_const.mul hCast).div_const _).cexp

/-- A vanishing finite Fréchet jet of the original periodic strength mode
remains vanishing in the relabeled Boozer disk. All coordinate and phase
factors are the actual ones used in the normalized physical estimate. -/
theorem fixedBoozerStrengthTaylor_zero_under_relabeling (m : ℤ) (n : ℕ) {B X : ℝ × Vec3 ℝ → Vec3 ℝ}
    {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    (hR0 : relabel 0 = 0) (hR : ContDiffAt ℝ n relabel 0) (hPhase : ContDiffAt ℝ n phase 0)
    (hMode : ContDiffAt ℝ n (fixedBoozerStrengthMode m B X) 0)
    (hZero : ∀ k ≤ n, iteratedFDeriv ℝ k (fixedBoozerStrengthMode m B X) 0 = 0)
    (hF : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      ContDiffAt ℝ 2 (fixedBoozerStrength B X (relabel w)) (0,t))
    (hP : ∀ᶠ w : Transverse in 𝓝 0, ∀ᶠ δ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X (relabel w) (δ,t)) (2*Real.pi)) :
    complexDiskTaylor (fixedBoozerStrengthMode m B (spatiallyRelabeledBoozerChart X relabel phase)) n = 0 := by
  let f := fixedBoozerStrengthMode m B X
  let c := fun w : Transverse => fourier m ((-phase (relabel w) : ℝ) : AddCircle (2*Real.pi))
  have hEqual : fixedBoozerStrengthMode m B (spatiallyRelabeledBoozerChart X relabel phase) =ᶠ[𝓝 0]
      fun w => c w * (f ∘ relabel) w := by
    filter_upwards [hF,hP] with w hf hp
    exact fixedBoozerStrengthMode_spatialRelabeling m relabel phase w hf hp
  have hPhase' : ContDiffAt ℝ n phase (relabel 0) := by rwa [hR0]
  have hC : ContDiffAt ℝ n c 0 := circlePhase_contDiffAt m ((hPhase'.comp 0 hR).neg)
  have hMode' : ContDiffAt ℝ n f (relabel 0) := by rwa [hR0]
  have hZero' (k : ℕ) (hk : k ≤ n) : iteratedFDeriv ℝ k (f ∘ relabel) 0 = 0 :=
    iteratedFDeriv_comp_zero_of_outer_zero hk hMode' hR (fun j hj => by simpa only [hR0] using hZero j hj)
  apply (complexDiskTaylor_congr hEqual n).trans
  apply complexDiskTaylor_eq_zero_of_iteratedFDeriv_eq_zero (hC.mul (hMode'.comp 0 hR))
  intro k hk
  exact iteratedFDeriv_mul_zero_of_right_zero hk hC (hMode'.comp 0 hR) hZero'

/-- The finite original-coordinate QA condition implies the vanishing
axis displacement for a mode using the same aligned chart as the
physical estimate. -/
theorem vacuumRigidity_of_finite_original_BoozerQA {m : ℤ} (hm : 2 ≤ m.natAbs)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    {R Z : Transverse → ℝ × ℝ → ℝ} {F G : ℂ}
    (hR0 : relabel 0 = 0) (hR : ContDiffAt ℝ 3 relabel 0) (hPhase : ContDiffAt ℝ 3 phase 0)
    (hMode : ContDiffAt ℝ 3 (fixedBoozerStrengthMode m B X) 0)
    (hQA : ∀ k ≤ 3, iteratedFDeriv ℝ k (fixedBoozerStrengthMode m B X) 0 = 0)
    (hF : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      ContDiffAt ℝ 2 (fixedBoozerStrength B X (relabel w)) (0,t))
    (hP : ∀ᶠ w : Transverse in 𝓝 0, ∀ᶠ δ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X (relabel w) (δ,t)) (2*Real.pi))
    (hFixed : chartStrengthMode m B R Z =ᶠ[𝓝 0]
      fixedBoozerStrengthMode m B (spatiallyRelabeledBoozerChart X relabel phase))
    (hBound : let P := complexDiskTaylor (chartStrengthMode m B R Z) 3
      diskCoeff P 0 0 = 0 → diskCoeff P 1 0 = 0 → diskCoeff P 0 1 = 0 →
      optimalSq ((m : ℝ)^2) F G ≤ rmsSq (quadraticTrace (diskStrengthJet P)) +
        rmsSq (cubicTrace (diskStrengthJet P))) : F = 0 ∧ G = 0 :=
  vacuumRigidity_of_finite_fixedBoozerQA hm hFixed
    (fixedBoozerStrengthTaylor_zero_under_relabeling m 3 hR0 hR hPhase hMode hQA hF hP) hBound

end GarrenBoozer.Vacuum
