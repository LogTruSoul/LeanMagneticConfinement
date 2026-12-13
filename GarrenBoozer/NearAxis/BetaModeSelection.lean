import GarrenBoozer.NearAxis.BoozerPressureModes
import GarrenBoozer.NearAxis.BetaPolynomialModes

/-! Nonresonant periodic selection for the actual transverse derivatives
of beta. Testing a real C² beta trace in a nonzero toroidal mode gives a
homogeneous finite-dimensional rotation equation at each order. -/

namespace GarrenBoozer.NearAxis

open AddCircle Geometry Filter
open scoped Nat Topology

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem transverse_of_basis (y : Transverse) :
    y = y 0 • transverseBasis 0 + y 1 • transverseBasis 1 := by
  ext i
  fin_cases i <;> simp [transverseBasis]

theorem betaTrace_selected_coefficients
    {β : Transverse → C(AddCircle (2 * Real.pi), ℂ)}
    (m : ℤ) (hm : m ≠ 0) (ω : ℝ)
    (hSelect₁ : ((m : ℂ)*Complex.I)^2+(ω : ℂ)^2 = 0 →
      fourierCoefficientCLM m (fderiv ℝ β 0 (transverseBasis 0)) = 0)
    (hSelect₂ : ((m : ℂ)*Complex.I)^2+4*(ω : ℂ)^2 = 0 →
      fourierCoefficientCLM m (fderiv ℝ (fderiv ℝ β) 0 (transverseBasis 0) (transverseBasis 0)) = 0)
    (hβ : ContDiffAt ℝ 2 β 0)
    (hMode : ∀ y : Transverse, y ≠ 0 → ∀ k ≤ 2,
      ((m : ℂ)*Complex.I) * fourierCoeff
        (((k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => β (r • y)) 0 : C(AddCircle (2 * Real.pi), ℂ)) :
          AddCircle (2 * Real.pi) → ℂ) m +
      fourierCoeff ((pitchPoloidalCoefficients β y ω k : C(AddCircle (2 * Real.pi), ℂ)) :
        AddCircle (2 * Real.pi) → ℂ) m = 0) :
    let C := (fourierCoefficientCLM m (T := 2 * Real.pi)).restrictScalars ℝ
    C (β 0) = 0 ∧ (∀ y, C (fderiv ℝ β 0 y) = 0) ∧
      (∀ y z, C (fderiv ℝ (fderiv ℝ β) 0 y z) = 0) := by
  intro C
  let d := (m : ℂ)*Complex.I
  have hd : d ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
  let e₀ := transverseBasis 0
  let e₁ := transverseBasis 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have he := congrFun h (0 : Fin 2)
    simp [e₀, transverseBasis] at he
  have he₁ : e₁ ≠ 0 := by
    intro h
    have he := congrFun h (1 : Fin 2)
    simp [e₁, transverseBasis] at he
  have he₂ : e₀+e₁ ≠ 0 := by
    intro h
    have he := congrFun h (0 : Fin 2)
    simp [e₀, e₁, transverseBasis] at he
  have hpol₀ : poloidalGenerator e₀ = e₁ := by simp [e₀, e₁, poloidalGenerator, transverseBasis]
  have hpol₁ : poloidalGenerator e₁ = -e₀ := by simp [e₀, e₁, poloidalGenerator, transverseBasis]
  have hpol₂ : poloidalGenerator (e₀+e₁) = e₁-e₀ := by
    simp [e₀, e₁, poloidalGenerator, transverseBasis]
  have hFC (f : C(AddCircle (2 * Real.pi), ℂ)) : fourierCoeff (f : AddCircle (2 * Real.pi) → ℂ) m = C f := by
    exact (fourierCoefficientCLM_apply m f).symm
  have h0 : d*C (β 0) = 0 := by
    have hz : fourierCoeff (0 : AddCircle (2 * Real.pi) → ℂ) m = 0 := by simp [fourierCoeff]
    simpa [d, pitchPoloidalCoefficients, hFC, hz] using hMode e₀ he₀ 0 (by decide)
  let A : Transverse →L[ℝ] ℂ := C.comp (fderiv ℝ β 0)
  have h₁ (y : Transverse) (hy : y ≠ 0) : d*A y + (ω : ℂ)*A (poloidalGenerator y) = 0 := by
    have h := hMode y hy 1 (by decide)
    have hβ' : ContDiffAt ℝ (1 : ℕ) β 0 := hβ.of_le (by norm_num)
    rw [iteratedDeriv_diskRay β y 1 hβ', hFC, hFC] at h
    simpa [d, A, Complex.real_smul, pitchPoloidalCoefficients] using h
  have heq₀ : d*A e₀+(ω : ℂ)*A e₁ = 0 := by simpa only [hpol₀] using h₁ e₀ he₀
  have heq₁ : d*A e₁-(ω : ℂ)*A e₀ = 0 := by simpa [hpol₁,sub_eq_add_neg] using h₁ e₁ he₁
  obtain ⟨hA₀,hA₁⟩ : A e₀ = 0 ∧ A e₁ = 0 := by
    by_cases hDet : d^2+(ω : ℂ)^2 = 0
    · have hA₀ : A e₀ = 0 := hSelect₁ hDet
      rw [hA₀,mul_zero,sub_zero] at heq₁
      exact ⟨hA₀,(mul_eq_zero.mp heq₁).resolve_left hd⟩
    · exact beta_linear_homogeneous_zero d ω _ _ hDet heq₀ heq₁
  let H := fun y z => C ((fderiv ℝ (fderiv ℝ β) 0) y z)
  have hsym (y z : Transverse) : H y z = H z y :=
    congrArg C ((hβ.isSymmSndFDerivAt (by norm_num)).eq y z)
  have h₂ (y : Transverse) (hy : y ≠ 0) :
      d*H y y / 2 + (ω : ℂ)*H y (poloidalGenerator y) = 0 := by
    have h := hMode y hy 2 le_rfl
    rw [iteratedDeriv_diskRay β y 2 hβ, iteratedFDeriv_two_apply, hFC, hFC] at h
    norm_num [d, H, Complex.real_smul, pitchPoloidalCoefficients] at h ⊢
    linear_combination h
  let a := H e₀ e₀
  let b := H e₀ e₁
  let c := H e₁ e₁
  have hh₀ : d*a/2 + (ω : ℂ)*b = 0 := by simpa [a, b, hpol₀] using h₂ e₀ he₀
  have hh₁ : d*c/2 - (ω : ℂ)*b = 0 := by
    simpa [c, b, hpol₁, H, hsym, sub_eq_add_neg] using h₂ e₁ he₁
  have hh₂ : d*(a+2*b+c)/2 + (ω : ℂ)*(c-a) = 0 := by
    have h := h₂ (e₀+e₁) he₂
    rw [hpol₂] at h
    have hs : H e₁ e₀ = H e₀ e₁ := hsym _ _
    simp only [H, map_add, map_sub, add_apply] at h hs
    dsimp [a, b, c, H]
    rw [hs] at h
    linear_combination h
  have htrace : d*(a+c) = 0 := by linear_combination 2*(hh₀+hh₁)
  have hAC := (mul_eq_zero.mp htrace).resolve_left hd
  have hdiff : d*((a-c)/2) + (ω : ℂ)*(2*b) = 0 := by linear_combination hh₀-hh₁
  have hcross : d*(2*b) - 4*(ω : ℂ)*((a-c)/2) = 0 := by
    linear_combination 2*(hh₂-hh₀-hh₁)
  obtain ⟨ha,hb⟩ : (a-c)/2 = 0 ∧ 2*b = 0 := by
    by_cases hDet : d^2+4*(ω : ℂ)^2 = 0
    · have ha₀ : a = 0 := hSelect₂ hDet
      have ha : (a-c)/2 = 0 := by linear_combination ha₀-hAC/2
      rw [ha,mul_zero,sub_zero] at hcross
      exact ⟨ha,(mul_eq_zero.mp hcross).resolve_left hd⟩
    · exact beta_quadratic_homogeneous_zero d ω _ _ hDet hdiff hcross
  have hzero₀ : H e₀ e₀ = 0 := by change a = 0; linear_combination ha+hAC/2
  have hzero₁ : H e₀ e₁ = 0 := by change b = 0; linear_combination hb/2
  have hzero₂ : H e₁ e₀ = 0 := by rw [hsym, hzero₁]
  have hzero₃ : H e₁ e₁ = 0 := by change c = 0; linear_combination hAC/2-ha
  refine ⟨(mul_eq_zero.mp h0).resolve_left hd, ?_, ?_⟩
  · intro y
    change A y = 0
    conv_lhs => rw [transverse_of_basis y]
    simpa [e₀, e₁, map_add, map_smul] using
      congrArg₂ (fun x z : ℂ => y 0 • x + y 1 • z) hA₀ hA₁
  · intro y z
    change H y z = 0
    have hsum : H (y 0 • e₀ + y 1 • e₁) (z 0 • e₀ + z 1 • e₁) = 0 := by
      simp only [H, map_add, map_smul, add_apply, smul_apply] at hzero₀ hzero₁ hzero₂ hzero₃ ⊢
      rw [hzero₀, hzero₁, hzero₂, hzero₃]
      simp
    convert hsum using 2 <;> exact transverse_of_basis _

theorem betaTrace_nonresonant_coefficients
    {β : Transverse → C(AddCircle (2 * Real.pi), ℂ)}
    (m : ℤ) (hm : m ≠ 0) (ω : ℝ)
    (hw : ∀ j : ℤ, (j : ℝ) ≠ ω) (h₂w : ∀ j : ℤ, (j : ℝ) ≠ 2*ω)
    (hβ : ContDiffAt ℝ 2 β 0)
    (hMode : ∀ y : Transverse, y ≠ 0 → ∀ k ≤ 2,
      ((m : ℂ)*Complex.I) * fourierCoeff
        (((k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => β (r • y)) 0 : C(AddCircle (2 * Real.pi), ℂ)) :
          AddCircle (2 * Real.pi) → ℂ) m +
      fourierCoeff ((pitchPoloidalCoefficients β y ω k : C(AddCircle (2 * Real.pi), ℂ)) :
        AddCircle (2 * Real.pi) → ℂ) m = 0) :
    let C := (fourierCoefficientCLM m (T := 2 * Real.pi)).restrictScalars ℝ
    C (β 0) = 0 ∧ (∀ y, C (fderiv ℝ β 0 y) = 0) ∧
      (∀ y z, C (fderiv ℝ (fderiv ℝ β) 0 y z) = 0) := by
  obtain ⟨_,h₁,h₂⟩ := beta_rotation_factors ω m hm hw h₂w
  exact betaTrace_selected_coefficients m hm ω (fun h => (h₁ h).elim) (fun h => (h₂ h).elim) hβ hMode

private theorem constant_of_nonzero_coefficients_eq_zero
    (f : C(AddCircle (2 * Real.pi), ℂ))
    (h : ∀ m : ℤ, m ≠ 0 → fourierCoeff (f : AddCircle (2 * Real.pi) → ℂ) m = 0)
    (t : AddCircle (2 * Real.pi)) : f t = fourierCoeff (f : AddCircle (2 * Real.pi) → ℂ) 0 := by
  have hsum := reconstruct_of_fourier_support f {0}
    (fun m hm => h m (by simpa using hm)) t
  simpa using hsum

def BetaHomogeneousModesRemoved
    (β : Transverse → C(AddCircle (2 * Real.pi), ℂ)) (ω : ℝ) : Prop :=
  ∀ (m : ℤ), m ≠ 0 →
    let d := (m : ℂ)*Complex.I
    (d^2+(ω : ℂ)^2 = 0 → fourierCoefficientCLM m (fderiv ℝ β 0 (transverseBasis 0)) = 0) ∧
    (d^2+4*(ω : ℂ)^2 = 0 →
      fourierCoefficientCLM m (fderiv ℝ (fderiv ℝ β) 0 (transverseBasis 0) (transverseBasis 0)) = 0)

theorem betaHomogeneousModesRemoved_of_nonresonance
    (β : Transverse → C(AddCircle (2 * Real.pi), ℂ)) (ω : ℝ)
    (hw : ∀ j : ℤ, (j : ℝ) ≠ ω) (h₂w : ∀ j : ℤ, (j : ℝ) ≠ 2*ω) :
    BetaHomogeneousModesRemoved β ω := by
  intro m hm
  obtain ⟨_,h₁,h₂⟩ := beta_rotation_factors ω m hm hw h₂w
  exact ⟨fun h => (h₁ h).elim,fun h => (h₂ h).elim⟩

/-- Removing the free homogeneous coefficient in each resonant block
selects a toroidally constant actual transverse β jet. -/
theorem betaTrace_toroidally_constant_of_selected_modes
    {β : Transverse → C(AddCircle (2 * Real.pi), ℂ)}
    (ω : ℝ) (hSelected : BetaHomogeneousModesRemoved β ω)
    (hβ : ContDiffAt ℝ 2 β 0)
    (hMode : ∀ (m : ℤ), m ≠ 0 → ∀ y : Transverse, y ≠ 0 → ∀ k ≤ 2,
      ((m : ℂ)*Complex.I) * fourierCoeff
        (((k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => β (r • y)) 0 : C(AddCircle (2 * Real.pi), ℂ)) :
          AddCircle (2 * Real.pi) → ℂ) m +
      fourierCoeff ((pitchPoloidalCoefficients β y ω k : C(AddCircle (2 * Real.pi), ℂ)) :
        AddCircle (2 * Real.pi) → ℂ) m = 0)
    (s t : AddCircle (2 * Real.pi)) :
    β 0 s = β 0 t ∧ (∀ y, fderiv ℝ β 0 y s = fderiv ℝ β 0 y t) ∧
      (∀ y z, fderiv ℝ (fderiv ℝ β) 0 y z s = fderiv ℝ (fderiv ℝ β) 0 y z t) := by
  have hC (f : C(AddCircle (2 * Real.pi), ℂ))
      (hf : ∀ (m : ℤ), m ≠ 0 → fourierCoefficientCLM m f = 0) : f s = f t := by
    have hf' m hm := (fourierCoefficientCLM_apply m f) ▸ hf m hm
    exact (constant_of_nonzero_coefficients_eq_zero f hf' s).trans
      (constant_of_nonzero_coefficients_eq_zero f hf' t).symm
  have h := fun m hm => betaTrace_selected_coefficients m hm ω (hSelected m hm).1
    (hSelected m hm).2 hβ (hMode m hm)
  exact ⟨hC _ (fun m hm => (h m hm).1), fun y => hC _ (fun m hm => (h m hm).2.1 y),
    fun y z => hC _ (fun m hm => (h m hm).2.2 y z)⟩

theorem betaTrace_nonresonant_toroidally_constant
    {β : Transverse → C(AddCircle (2 * Real.pi), ℂ)}
    (ω : ℝ) (hw : ∀ j : ℤ, (j : ℝ) ≠ ω) (h₂w : ∀ j : ℤ, (j : ℝ) ≠ 2*ω)
    (hβ : ContDiffAt ℝ 2 β 0)
    (hMode : ∀ (m : ℤ), m ≠ 0 → ∀ y : Transverse, y ≠ 0 → ∀ k ≤ 2,
      ((m : ℂ)*Complex.I) * fourierCoeff
        (((k ! : ℝ)⁻¹ • iteratedDeriv k (fun r : ℝ => β (r • y)) 0 : C(AddCircle (2 * Real.pi), ℂ)) :
          AddCircle (2 * Real.pi) → ℂ) m +
      fourierCoeff ((pitchPoloidalCoefficients β y ω k : C(AddCircle (2 * Real.pi), ℂ)) :
        AddCircle (2 * Real.pi) → ℂ) m = 0)
    (s t : AddCircle (2 * Real.pi)) :
    β 0 s = β 0 t ∧ (∀ y, fderiv ℝ β 0 y s = fderiv ℝ β 0 y t) ∧
      (∀ y z, fderiv ℝ (fderiv ℝ β) 0 y z s = fderiv ℝ (fderiv ℝ β) 0 y z t) :=
  betaTrace_toroidally_constant_of_selected_modes ω
    (betaHomogeneousModesRemoved_of_nonresonance β ω hw h₂w) hβ hMode s t

theorem boozerBeta_toroidally_constant_of_mhd
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N : ℝ} {strength : Transverse → ℝ}
    {βTrace βthetaTrace : Transverse → C(AddCircle (2 * Real.pi), ℂ)} (ω ω₂ : ℝ)
    (hw : ∀ j : ℤ, (j : ℝ) ≠ ω) (h₂w : ∀ j : ℤ, (j : ℝ) ≠ 2*ω)
    (hβ : ContDiffAt ℝ 2 βTrace 0)
    (hTrace : ∀ᶠ y : Transverse in 𝓝 (0 : Transverse), ∀ theta : ℝ,
      βTrace y (theta : AddCircle (2 * Real.pi)) = (β (transverseSlice theta y) : ℂ))
    (htheta : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      βthetaTrace (r • w) (theta : AddCircle (2 * Real.pi)) =
        (fderiv ℝ β (transverseSlice theta (r • w)) basisPhi : ℂ))
    (hPitch : DiskPeano 2 (fun y => ι (B₀*diskRadiusSquared y/2) - N)
      (MvPolynomial.C ω + MvPolynomial.C ω₂*radiusSquaredPolynomial))
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ theta : ℝ,
      b (transverseSlice theta (r • w)) = strength (r • w) ∧
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice theta (r • w)) B₀ N)
    (s t : AddCircle (2 * Real.pi)) :
    βTrace 0 s = βTrace 0 t ∧ (∀ y, fderiv ℝ βTrace 0 y s = fderiv ℝ βTrace 0 y t) ∧
      (∀ y z, fderiv ℝ (fderiv ℝ βTrace) 0 y z s = fderiv ℝ (fderiv ℝ βTrace) 0 y z t) := by
  apply betaTrace_nonresonant_toroidally_constant ω hw h₂w hβ _ s t
  intro m hm y hy
  have h := boozerPressureRay_of_mhd m hm y hy ω ω₂ hβ hTrace (htheta y hy) hPitch (hTube y hy)
  have hd : (2*Real.pi*Complex.I*m/(↑(2*Real.pi) : ℂ)) = (m : ℂ)*Complex.I := by
    apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (by positivity : (2 : ℝ)*Real.pi ≠ 0))).2
    push_cast
    ring
  dsimp only at h
  rw [hd] at h
  exact h

end

end GarrenBoozer.NearAxis
