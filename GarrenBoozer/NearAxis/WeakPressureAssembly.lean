import GarrenBoozer.NearAxis.WeakPressureRow
import GarrenBoozer.NearAxis.RadialPitch
import GarrenBoozer.Foundations.CompactTrace

/-! Tested magnetic differential equations for beta with its actual C²
transverse derivatives. -/

namespace GarrenBoozer.NearAxis

open Asymptotics Filter AddCircle MeasureTheory
open scoped Topology Nat BigOperators

noncomputable section

/-- The angular term's coefficients in a radial Taylor expansion through
order two, before taking a toroidal Fourier mode. -/
def pitchPoloidalCoefficients {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : Transverse → V) (w : Transverse) (ω : ℝ) (k : ℕ) : V :=
  if k = 1 then ω • fderiv ℝ β 0 (poloidalGenerator w)
  else if k = 2 then ω • fderiv ℝ (fderiv ℝ β) 0 w (poloidalGenerator w)
  else 0

theorem pitchPoloidal_peano_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β : Transverse → V} {p : Transverse → ℝ} (w : Transverse) (hw : w ≠ 0) (ω ω₂ : ℝ)
    (hβ : ContDiffAt ℝ 2 β 0)
    (hPitch : DiskPeano 2 p (MvPolynomial.C ω + MvPolynomial.C ω₂*radiusSquaredPolynomial)) :
    (fun r => p (r • w) • fderiv ℝ β (r • w) (poloidalGenerator (r • w)) -
      ∑ k ∈ Finset.range 3, r^k • pitchPoloidalCoefficients β w ω k)
      =o[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
  refine (pitchPoloidal_radial_peano hβ ω ω₂ hPitch w hw).congr_left (fun r => ?_)
  simp [pitchPoloidalCoefficients, Finset.sum_range_succ, sub_sub]

/-- The physical weak pressure row on an arbitrary nonzero radial ray.
The pressure-profile terms have their own scalar Peano expansion, while
the differentiated beta term is built from genuine disk derivatives. -/
theorem weakPressureRay_coefficients {T : ℝ} [Fact (0 < T)]
    {β : Transverse → C(AddCircle T, ℂ)} {p : Transverse → ℝ}
    {βφ : ℝ → AddCircle T → ℂ} {source : ℝ → C(AddCircle T, ℂ)}
    {s : ℕ → C(AddCircle T, ℂ)} (m : ℤ) (w : Transverse) (hw : w ≠ 0) (ω ω₂ : ℝ)
    (hβ : ContDiffAt ℝ 2 β 0)
    (hPitch : DiskPeano 2 p (MvPolynomial.C ω +
      MvPolynomial.C ω₂*radiusSquaredPolynomial))
    (hSource : (fun r => source r - ∑ k ∈ Finset.range 3, r^k • s k)
      =o[𝓝[>] (0 : ℝ)] (fun r => r^2))
    (hWeak : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), WeakToroidalDerivative (β (r • w)) (βφ r))
    (hInt : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Integrable (βφ r) haarAddCircle)
    (hRaw : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ θ : AddCircle T,
      βφ r θ + ((p (r • w) • fderiv ℝ β (r • w) (poloidalGenerator (r • w))) + source r) θ = 0) :
    let d : ℂ := 2*Real.pi*Complex.I*m/T
    let b : ℝ → C(AddCircle T, ℂ) := fun r => β (r • w)
    ∀ k ≤ 2,
      d * fourierCoeff (((k ! : ℝ)⁻¹ • iteratedDeriv k b 0 : C(AddCircle T, ℂ)) :
          AddCircle T → ℂ) m +
        fourierCoeff ((pitchPoloidalCoefficients β w ω k + s k : C(AddCircle T, ℂ)) :
          AddCircle T → ℂ) m = 0 := by
  intro d b
  let l : ℝ →L[ℝ] Transverse := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hb : ContDiffAt ℝ (2 : WithTop ℕ∞) b 0 := by
    have hc : ContDiffAt ℝ (2 : WithTop ℕ∞) β (l 0) := by simpa using hβ
    exact hc.comp 0 l.contDiff.contDiffAt
  let A := fun r : ℝ => p (r • w) • fderiv ℝ β (r • w) (poloidalGenerator (r • w))
  have hA := pitchPoloidal_peano_sum w hw ω ω₂ hβ hPitch
  have hRest : (fun r => A r + source r -
      ∑ k ∈ Finset.range 3, r^k • (pitchPoloidalCoefficients β w ω k + s k))
      =o[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
    refine (hA.add hSource).congr_left (fun r => ?_)
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  exact weakPressureRow_taylor_of_vanishing (n := 2) m hb hRest hWeak hInt hRaw

/-- A toroidally constant source in the physical magnetic differential
equation contributes only to the zero mode, before Taylor extraction. -/
theorem weakPressureRay_nonzeroMode {T : ℝ} [Fact (0 < T)]
    {β : Transverse → C(AddCircle T, ℂ)} {p : Transverse → ℝ}
    {βφ : ℝ → C(AddCircle T, ℂ)} {source : ℝ → ℂ}
    (m : ℤ) (hm : m ≠ 0) (w : Transverse) (hw : w ≠ 0) (ω ω₂ : ℝ)
    (hβ : ContDiffAt ℝ 2 β 0)
    (hPitch : DiskPeano 2 p (MvPolynomial.C ω + MvPolynomial.C ω₂*radiusSquaredPolynomial))
    (hWeak : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), WeakToroidalDerivative (β (r • w)) (βφ r))
    (hRaw : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ θ : AddCircle T,
      βφ r θ + (p (r • w) • fderiv ℝ β (r • w) (poloidalGenerator (r • w))) θ + source r = 0) :
    let d : ℂ := 2*Real.pi*Complex.I*m/T
    let b : ℝ → C(AddCircle T, ℂ) := fun r => β (r • w)
    ∀ k ≤ 2,
      d * fourierCoeff (((k ! : ℝ)⁻¹ • iteratedDeriv k b 0 : C(AddCircle T, ℂ)) :
        AddCircle T → ℂ) m +
      fourierCoeff ((pitchPoloidalCoefficients β w ω k : C(AddCircle T, ℂ)) : AddCircle T → ℂ) m = 0 := by
  intro d b
  let l : ℝ →L[ℝ] Transverse := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hb : ContDiffAt ℝ (2 : WithTop ℕ∞) b 0 := by
    have hc : ContDiffAt ℝ (2 : WithTop ℕ∞) β (l 0) := by simpa using hβ
    exact hc.comp 0 l.contDiff.contDiffAt
  apply weakPressureRow_coefficients (n := 2) m hWeak (radialTaylor_littleO_of_contDiffAt hb)
    (pitchPoloidal_peano_sum w hw ω ω₂ hβ hPitch)
  filter_upwards [hRaw] with r hRow
  let A : C(AddCircle T, ℂ) := p (r • w) • fderiv ℝ β (r • w) (poloidalGenerator (r • w))
  have hInt (f : C(AddCircle T, ℂ)) : Integrable f haarAddCircle :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSum : ((βφ r : AddCircle T → ℂ) + (A : AddCircle T → ℂ)) = fun _ => -source r := by
    funext θ
    exact eq_neg_of_add_eq_zero_left (hRow θ)
  change (fourierCoeff (βφ r) + fourierCoeff A) m = 0
  rw [← congrFun (fourierCoeff.add (hInt (βφ r)) (hInt A)) m, hSum, fourierCoeff_const]
  simp [hm]

end

end GarrenBoozer.NearAxis
