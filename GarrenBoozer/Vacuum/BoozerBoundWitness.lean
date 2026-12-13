import GarrenBoozer.Vacuum.StrengthModeRelabeling
import GarrenBoozer.Vacuum.ZeroPitchFromQA

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

noncomputable def relabeledGeometricRadius (X : ℝ × Vec3 ℝ → Vec3 ℝ)
    (relabel : Transverse → Transverse) (phase : Transverse → ℝ)
    (w : Transverse) (p : ℝ × ℝ) : ℝ :=
  geometricChartRadius (pairedBoozerChart (spatiallyRelabeledBoozerChart X relabel phase)) ((p.1,w),p.2)

noncomputable def relabeledGeometricHeight (X : ℝ × Vec3 ℝ → Vec3 ℝ)
    (relabel : Transverse → Transverse) (phase : Transverse → ℝ)
    (w : Transverse) (p : ℝ × ℝ) : ℝ :=
  geometricChartHeight (pairedBoozerChart (spatiallyRelabeledBoozerChart X relabel phase)) ((p.1,w),p.2)

/-- The three physical RMS estimates for one mode of an actual labeled
family. Both the axis coefficients and the strength jet are computed
from that same family. -/
def VacuumModeRMSBounds (m : ℤ) (B : ℝ × Vec3 ℝ → Vec3 ℝ)
    (R Z : Transverse → ℝ × ℝ → ℝ) : Prop :=
  let P := complexDiskTaylor (chartStrengthMode m B R Z) 3
  diskCoeff P 0 0 = 0 → diskCoeff P 1 0 = 0 → diskCoeff P 0 1 = 0 →
  let x := (m : ℝ)^2
  let F := geometricAngularMode m (familyVariation (R 0))
  let Gm := geometricAngularMode m (familyVariation (Z 0))
  let g := diskStrengthJet P
  (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
  (g.g11 = 0 → x*(x-1)*‖Gm‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
  optimalSq x F Gm ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g)

/-- The relative labels and phase are the ones used in the actual
physical bound, with their finite-jet effect on the original strength
mode. This makes the bound and rigidity clauses share one witness. -/
structure VacuumBoozerModeWitness (m : ℤ) (B X : ℝ × Vec3 ℝ → Vec3 ℝ)
    (relabel : Transverse → Transverse) (phase : Transverse → ℝ) : Prop where
  axisLabel : relabel 0 = 0
  axisChartEq : ∀ δ t : ℝ,
    spatiallyRelabeledBoozerChart X relabel phase (δ,transverseSlice t 0) = X (δ,transverseSlice t 0)
  labelRegular : ContDiffAt ℝ 3 relabel 0
  phaseRegular : ContDiffAt ℝ 3 phase 0
  originalStrengthRegular : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
    ContDiffAt ℝ 2 (fixedBoozerStrength B X (relabel w)) (0,t)
  originalStrengthPeriodic : ∀ᶠ w : Transverse in 𝓝 0, ∀ᶠ δ in 𝓝 0,
    Function.Periodic (fun t => fixedBoozerStrength B X (relabel w) (δ,t)) (2*Real.pi)
  relabeledModeEq :
    chartStrengthMode m B (relabeledGeometricRadius X relabel phase) (relabeledGeometricHeight X relabel phase)
      =ᶠ[𝓝 0] fixedBoozerStrengthMode m B (spatiallyRelabeledBoozerChart X relabel phase)
  bounds : VacuumModeRMSBounds m B (relabeledGeometricRadius X relabel phase) (relabeledGeometricHeight X relabel phase)

/-- The original and aligned charts give the same cylindrical positions
on the physical axis at every parameter and geometric toroidal angle. -/
theorem VacuumBoozerModeWitness.axisGeometricCoordinates
    {m : ℤ} {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    (h : VacuumBoozerModeWitness m B X relabel phase) :
    relabeledGeometricRadius X relabel phase 0 =
      (fun p : ℝ × ℝ => geometricChartRadius (pairedBoozerChart X) ((p.1,0),p.2)) ∧
    relabeledGeometricHeight X relabel phase 0 =
      (fun p : ℝ × ℝ => geometricChartHeight (pairedBoozerChart X) ((p.1,0),p.2)) := by
  let Y := spatiallyRelabeledBoozerChart X relabel phase
  have hEq (δ t : ℝ) : pairedBoozerChart Y ((δ,0),t) = pairedBoozerChart X ((δ,0),t) := h.axisChartEq δ t
  have hAngle (δ t : ℝ) : geometricChartAngle (pairedBoozerChart Y) ((δ,0),t) =
      geometricChartAngle (pairedBoozerChart X) ((δ,0),t) := by
    dsimp only [geometricChartAngle]
    rw [hEq]
  have hInv (δ t : ℝ) : periodicAngularInverse (geometricChartAngle (pairedBoozerChart Y)) ((δ,0),t) =
      periodicAngularInverse (geometricChartAngle (pairedBoozerChart X)) ((δ,0),t) := by
    unfold periodicAngularInverse
    exact congrArg (fun f : ℝ → ℝ => Function.invFun f t) (funext (hAngle δ))
  constructor
  · funext p
    change geometricChartRadius (pairedBoozerChart Y) ((p.1,0),p.2) =
      geometricChartRadius (pairedBoozerChart X) ((p.1,0),p.2)
    dsimp only [geometricChartRadius]
    rw [hInv,hEq]
  · funext p
    change geometricChartHeight (pairedBoozerChart Y) ((p.1,0),p.2) =
      geometricChartHeight (pairedBoozerChart X) ((p.1,0),p.2)
    dsimp only [geometricChartHeight]
    rw [hInv,hEq]

theorem VacuumBoozerModeWitness.rigidity {m : ℤ} (hm : 2 ≤ m.natAbs)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    (h : VacuumBoozerModeWitness m B X relabel phase)
    (hMode : ContDiffAt ℝ 3 (fixedBoozerStrengthMode m B X) 0)
    (hQA : ∀ k ≤ 3, iteratedFDeriv ℝ k (fixedBoozerStrengthMode m B X) 0 = 0) :
    geometricAngularMode m (familyVariation (relabeledGeometricRadius X relabel phase 0)) = 0 ∧
      geometricAngularMode m (familyVariation (relabeledGeometricHeight X relabel phase 0)) = 0 :=
  vacuumRigidity_of_finite_original_BoozerQA hm h.axisLabel h.labelRegular h.phaseRegular hMode hQA
    h.originalStrengthRegular h.originalStrengthPeriodic h.relabeledModeEq
    (fun a b c => (h.bounds a b c).2.2)

theorem fixedBoozerStrength_contDiffAt {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {w : Transverse} {t : ℝ}
    (hX : ContDiffAt ℝ 2 X (0,transverseSlice t w))
    (hB : ContDiffAt ℝ 2 B (0,X (0,transverseSlice t w)))
    (hPositive : let b := B (0,X (0,transverseSlice t w)); 0 < b ⬝ᵥ b) :
    ContDiffAt ℝ 2 (fixedBoozerStrength B X w) (0,t) := by
  let chart := fun p : ℝ × ℝ => X (p.1,transverseSlice p.2 w)
  let b := fun p : ℝ × ℝ => B (p.1,chart p)
  have hSlice : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => transverseSlice p.2 w) (0,t) := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i <;> simp [transverseSlice_coordinates] <;> fun_prop
  have hC : ContDiffAt ℝ 2 chart (0,t) := hX.comp (0,t) (contDiff_fst.contDiffAt.prodMk hSlice)
  have hBC : ContDiffAt ℝ 2 b (0,t) := hB.comp (0,t) (contDiff_fst.contDiffAt.prodMk hC)
  have hDot : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => b p ⬝ᵥ b p) (0,t) := by
    simp only [dotProduct,Fin.sum_univ_three]
    have h (i : Fin 3) := contDiffAt_pi.mp hBC i
    exact (((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2))
  exact hDot.sqrt hPositive.ne'

theorem cartesianToroidalReference_strengthSquared_pos (p : Vec3 ℝ) (hp : p 0^2+p 1^2 ≠ 0) :
    0 < cartesianToroidalReference p ⬝ᵥ cartesianToroidalReference p := by
  have hFlux : diskPsi 2 p = p 0^2+p 1^2 := by unfold diskPsi; ring
  apply Real.sqrt_pos.1
  rw [cartesianToroidalReference_measured_strength p (by rwa [hFlux]),hFlux]
  exact inv_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) hp.symm))

end GarrenBoozer.Vacuum
