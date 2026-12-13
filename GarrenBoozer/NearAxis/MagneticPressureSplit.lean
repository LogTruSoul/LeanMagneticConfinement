import GarrenBoozer.NearAxis.RadialPitch
import GarrenBoozer.Geometry.BoozerEquilibrium

/-! The physical magnetic differential equation on a regular Boozer disk.
The pitch multiplies a derivative along the infinitesimal rotation of the
transverse disk. The other source terms depend only on the transverse
point when the magnitude of the field is quasi-axisymmetric. -/

namespace GarrenBoozer.NearAxis

open Geometry

noncomputable section

def magneticPressureSource (B₀ : ℝ) (ι I G P : ℝ → ℝ) (strength : Transverse → ℝ)
    (w : Transverse) : ℝ :=
  let ψ := B₀ * diskRadiusSquared w / 2
  0 - deriv G ψ - ι ψ * deriv I ψ - deriv P ψ * ((G ψ + ι ψ * I ψ) / strength w ^ 2)

theorem magneticPressureRow_split_of_equilibrium {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β χ r : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ} {B₀ N φ : ℝ}
    {w : Transverse} {strength : Transverse → ℝ}
    (hEq : BoozerEquilibriumAt B chart p b β χ r ι I G P (transverseSlice φ w) B₀ N)
    (hQA : b (transverseSlice φ w) = strength w) :
    let ψ := B₀ * diskRadiusSquared w / 2
    fderiv ℝ β (transverseSlice φ w) basisPhi +
      ((ι ψ - N) * fderiv ℝ (β ∘ transverseSlice φ) w (poloidalGenerator w) +
        magneticPressureSource B₀ ι I G P strength w) = 0 := by
  intro ψ
  let z := transverseSlice φ w
  let c := evaluateDiskCoordinates z B₀ N ι I G β b
  have hSlice : HasFDerivAt (transverseSlice φ) transverseInclusion w :=
    transverseInclusion.hasFDerivAt.add_const _
  have hF := (hEq.betaDifferentiable.hasFDerivAt.comp w hSlice).fderiv
  have hψ : diskPsi B₀ z = ψ := by
    simp [z, ψ, diskPsi, transverseSlice_coordinates, diskRadiusSquared]
  have hψ' : diskPsi B₀ ![w 0, w 1, φ] = ψ := by
    simpa only [z, transverseSlice_coordinates] using hψ
  have hDir : c.direction = basisPhi + (ι ψ-N) • transverseInclusion (poloidalGenerator w) := by
    ext i
    fin_cases i <;>
      simp [c, z, evaluateDiskCoordinates, hψ', DiskCoordinates.direction, basisPhi,
        transverseSlice_coordinates, transverseInclusion, poloidalGenerator, transverseBasis,
        smul_eq_mul, mul_neg] <;> ring
  have hT : c.T = (G ψ + ι ψ * I ψ) / strength w ^ 2 := by
    simp [c, z, evaluateDiskCoordinates, hQA, hψ, DiskCoordinates.T, DiskCoordinates.H]
  have hι : c.iota = ι ψ := by simpa [c, evaluateDiskCoordinates] using congrArg ι hψ
  have hM := hEq.residuals.2.2.2.2
  change fderiv ℝ β z c.direction - deriv G (diskPsi B₀ z) - c.iota*deriv I (diskPsi B₀ z) -
    deriv P (diskPsi B₀ z)*c.T = 0 at hM
  rw [hDir, map_add, map_smul, hψ, hι, hT] at hM
  rw [hF, ContinuousLinearMap.comp_apply]
  unfold magneticPressureSource
  simp only [zero_sub]
  change _ + ((ι ψ-N) * fderiv ℝ β z (transverseInclusion (poloidalGenerator w)) +
    (-deriv G ψ - ι ψ*deriv I ψ - deriv P ψ*((G ψ + ι ψ * I ψ) / strength w ^ 2))) = 0
  simp only [smul_eq_mul] at hM
  linear_combination hM

end

end GarrenBoozer.NearAxis
