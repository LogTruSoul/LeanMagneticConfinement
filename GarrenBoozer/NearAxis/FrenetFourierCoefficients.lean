import GarrenBoozer.NearAxis.FrenetOffsetTaylor
import GarrenBoozer.NearAxis.RetainedOfRawGeometry
import GarrenBoozer.NearAxis.BoozerTargetNaturality
import GarrenBoozer.NearAxis.WeakParameterVariation
import GarrenBoozer.Vacuum.PeriodicCurlReduction

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Set Filter AddCircle
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

set_option synthInstance.maxHeartbeats 60000 in
/-- The physical shape and the physical toroidal derivative share
the prescribed Fourier multiplier at both parameter orders.
The fourth-order shape is used before truncation. -/
theorem uniformFrenetOffsets_fourierCoefficients
    {s : Set ℝ} {δ₀ : ℝ} (hs : IsOpen s) (hδ₀ : δ₀ ∈ s)
    {X : ℝ → Vec3 ℝ → Vec3 ℝ} {F : ℝ → ℝ → Fin 3 → Vec3 ℝ}
    (hChart : ∀ δ ∈ s, ∀ φ, ContDiffAt ℝ 4 (X δ) (transverseSlice φ 0))
    (hFrame : ∀ δ ∈ s, ∀ φ, ∀ i, DifferentiableAt ℝ (fun t => F δ t i) φ)
    (Q : DiskJetData (uniformTraceFunctions (X := AddCircle (2*Real.pi)) δ₀))
    (hQ : ∀ δ ∈ s, ∀ φ : ℝ,
      Q.map (parameterTraceEvaluation δ₀ δ (φ : AddCircle (2*Real.pi))) =
        (actualDiskJetData (physicalFrameOffsets (X δ) (diskAxisCurve (X δ)) (F δ)) φ).map Complex.ofRealHom)
    (i : Fin 3) (a : Fin 2 →₀ ℕ) (m : ℤ) :
    let f := uniformParameterAmplitudeHom (X := AddCircle (2*Real.pi)) δ₀
    let q := Q.truncateShapeCubic.map f
    let p := (q.shape i).coeff a
    let pφ := (q.toroidal i).coeff a
    fourierCoefficientCLM m pφ.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear ∧
    fourierCoefficientCLM m pφ.quadratic = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.quadratic := by
  intro f q p pφ
  let U := AddCircle (2*Real.pi)
  let A := (Q.truncateShapeCubic.shape i).coeff a
  let D := (Q.toroidal i).coeff a
  have hEval (δ : ℝ) (hδ : δ ∈ s) (φ : ℝ) :
      let Fδ := physicalFrameOffsets (X δ) (diskAxisCurve (X δ)) (F δ)
      A.val δ (φ : U) = ((diskTaylor (meridionalOffsets Fδ φ i) 3).coeff a : ℂ) ∧
      D.val δ (φ : U) = ((diskTaylor (meridionalOffsetsToroidal Fδ φ i) 3).coeff a : ℂ) := by
    intro Fδ
    have hS := congrArg (fun q' : DiskJetData ℂ => (q'.shape i).coeff a) (hQ δ hδ φ)
    have hT := congrArg (fun q' : DiskJetData ℂ => (q'.toroidal i).coeff a) (hQ δ hδ φ)
    constructor
    · change parameterTraceEvaluation δ₀ δ (φ : U) ((truncate 3 (Q.shape i)).coeff a) = _
      rw [← coeff_map, diskPolynomial_map_truncate, coeff_truncate]
      change (MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : U)) (Q.shape i)).coeff a =
        (MvPolynomial.map Complex.ofRealHom (diskTaylor (meridionalOffsets Fδ φ i) 4)).coeff a at hS
      rw [hS, ← coeff_truncate, ← diskPolynomial_map_truncate,
        truncate_diskTaylor _ (by decide : 3 ≤ 4), coeff_map]
      rfl
    · change (MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : U)) (Q.toroidal i)).coeff a =
        ((diskTaylor (meridionalOffsetsToroidal Fδ φ i) 3).coeff a : ℂ)
      change (MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : U)) (Q.toroidal i)).coeff a =
        (MvPolynomial.map Complex.ofRealHom (diskTaylor (meridionalOffsetsToroidal Fδ φ i) 3)).coeff a at hT
      rw [hT, coeff_map]
      rfl
  have hWeak : ∀ᶠ δ in 𝓝 δ₀, WeakToroidalDerivative (A.val δ) (D.val δ) := by
    filter_upwards [hs.mem_nhds hδ₀] with δ hδ
    apply Vacuum.weakToroidalDerivative_of_hasDerivAt
    intro φ
    let Fδ := physicalFrameOffsets (X δ) (diskAxisCurve (X δ)) (F δ)
    have he : (fun t : ℝ => A.val δ (t : U)) = Complex.ofRealCLM ∘
        (fun t => (diskTaylor (meridionalOffsets Fδ t i) 3).coeff a) :=
      funext (fun t => (hEval δ hδ t).1)
    rw [he,(hEval δ hδ φ).2]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ
      (hasDerivAt_FrenetOffsetTaylor_coeff i 3 le_rfl (hChart δ hδ) (hFrame δ hδ) a)
  have h := uniformAmplitude_weakAngularMode A.val D.val A.property D.property hWeak m
  rw [Vacuum.angularMultiplier] at h
  change fourierCoefficientCLM m (f D).linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m (f A).linear ∧
    fourierCoefficientCLM m (f D).quadratic = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m (f A).quadratic at h
  simpa only [p,pφ,q,DiskJetData.map,DiskJetData.truncateShapeCubic,coeff_map,A,D] using h

end GarrenBoozer.NearAxis
