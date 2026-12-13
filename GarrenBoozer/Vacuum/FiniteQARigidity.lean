import GarrenBoozer.Vacuum.ExactQA

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

/-- The first strength variation along fixed Boozer chart labels,
before using a geometric angular coordinate. -/
noncomputable def fixedBoozerStrength (B X : ℝ × Vec3 ℝ → Vec3 ℝ) (w : Transverse) (p : ℝ × ℝ) : ℝ :=
  let field := B (p.1,X (p.1,transverseSlice p.2 w))
  Real.sqrt (field ⬝ᵥ field)

noncomputable def fixedBoozerStrengthMode (m : ℤ) (B X : ℝ × Vec3 ℝ → Vec3 ℝ) (w : Transverse) : ℂ :=
  geometricAngularMode m (familyVariation (fixedBoozerStrength B X w))

/-- At the aligned circular reference, an angular relabeling changes no
first strength variation because the reference strength is angularly
constant. In particular the geometric-angle mode is the actual Boozer
mode in these same transverse labels. -/
theorem chartStrengthMode_eq_fixedBoozerStrengthMode (m : ℤ) {B X : ℝ × Vec3 ℝ → Vec3 ℝ}
    {w : Transverse} (hr : 0 < meridionalRadius w)
    (hC : ∀ t, ContDiffAt ℝ 2 (pairedBoozerChart X) ((0,w),t))
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (hRef : ∀ t : ℝ, X (0,transverseSlice t w) = meridionalRadius w • circleRadial t + w 1 • basisPhi)
    (hF : ∀ t : ℝ, DifferentiableAt ℝ (fixedBoozerStrength B X w) (0,t))
    (hStrength : ∀ s t : ℝ, fixedBoozerStrength B X w (0,s) = fixedBoozerStrength B X w (0,t)) :
    let R := fun (w : Transverse) (p : ℝ × ℝ) => geometricChartRadius (pairedBoozerChart X) ((p.1,w),p.2)
    let Z := fun (w : Transverse) (p : ℝ × ℝ) => geometricChartHeight (pairedBoozerChart X) ((p.1,w),p.2)
    chartStrengthMode m B R Z w = fixedBoozerStrengthMode m B X w := by
  intro R Z
  let chart := pairedBoozerChart X
  let label := periodicAngularInverse (geometricChartAngle chart)
  let f := fixedBoozerStrength B X w
  obtain ⟨hGeometry,hPosition⟩ := geometricChartCoordinates_of_periodic_cartesian hr hC hPeriodic hRef
  unfold chartStrengthMode fixedBoozerStrengthMode
  congr 1
  funext t
  let parameter := fun δ : ℝ => label ((δ,w),t)
  have hLift : ContDiffAt ℝ 2 (fun δ : ℝ => ((δ,w),t)) 0 := by fun_prop
  have hLabel : ContDiffAt ℝ 2 parameter 0 := by
    change ContDiffAt ℝ 2 (label ∘ fun δ => ((δ,w),t)) 0
    exact ContDiffAt.comp (0 : ℝ) (g := label) (hGeometry t).2.2.2.2.2.2.1 hLift
  have hLabel0 : parameter 0 = t := (hGeometry t).2.2.2.2.1
  have hEq : (fun δ : ℝ => measuredLineStrength B (R w) (Z w) δ t) =ᶠ[𝓝 0]
      fun δ => f (δ,parameter δ) := by
    have hK : Tendsto (fun δ : ℝ => (δ,w)) (𝓝 0) (𝓝 (0,w)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [hK.eventually hPosition] with δ hd
    have hP : X (δ,transverseSlice (parameter δ) w) = circularLinePosition (R w) (Z w) δ t :=
      (hd.2.2 t).2.1
    simp [measuredLineStrength,f,fixedBoozerStrength,hP]
  have hBase : (fun s : ℝ => f (0,s)) =ᶠ[𝓝 t] fun _ => f (0,t) :=
    Eventually.of_forall (fun s => hStrength s t)
  have hDer := angularRelabeling_firstVariation (hF t) (hLabel.differentiableAt (by norm_num)).hasDerivAt hLabel0 hBase
  exact (hDer.congr_of_eventuallyEq hEq).deriv

/-- The exact first-order QA condition through cubic degree, expressed as
a vanishing Boozer strength Taylor polynomial, forces the corresponding
nonrigid mode of the physical axis displacement to vanish. -/
theorem vacuumRigidity_of_finite_fixedBoozerQA {m : ℤ} (hm : 2 ≤ m.natAbs)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {R Z : Transverse → ℝ × ℝ → ℝ} {F G : ℂ}
    (hFixed : chartStrengthMode m B R Z =ᶠ[𝓝 0] fixedBoozerStrengthMode m B X)
    (hQA : complexDiskTaylor (fixedBoozerStrengthMode m B X) 3 = 0)
    (hBound : let P := complexDiskTaylor (chartStrengthMode m B R Z) 3
      diskCoeff P 0 0 = 0 → diskCoeff P 1 0 = 0 → diskCoeff P 0 1 = 0 →
      optimalSq ((m : ℝ)^2) F G ≤ rmsSq (quadraticTrace (diskStrengthJet P)) +
        rmsSq (cubicTrace (diskStrengthJet P))) : F = 0 ∧ G = 0 := by
  let P := complexDiskTaylor (chartStrengthMode m B R Z) 3
  have hP : P = 0 := (complexDiskTaylor_congr hFixed 3).trans hQA
  change diskCoeff P 0 0 = 0 → diskCoeff P 1 0 = 0 → diskCoeff P 0 1 = 0 → _ at hBound
  have hZero (i j : ℕ) : diskCoeff P i j = 0 := by simp [hP,diskCoeff]
  apply vacuumRigidity_of_joint_zeroRms (g := diskStrengthJet P) hm
    (hBound (hZero 0 0) (hZero 1 0) (hZero 0 1))
  · simp [hP,rmsSq,quadraticTrace,diskStrengthJet,diskCoeff]
  · simp [hP,rmsSq,cubicTrace,diskStrengthJet,diskCoeff]

end GarrenBoozer.Vacuum
