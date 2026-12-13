import GarrenBoozer.Vacuum.CanonicalBoozerGeometry

open Filter Topology Set Real MvPolynomial

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

/-- Exact quasi-axisymmetry in the original Boozer labels kills the
nonzero geometric angular strength modes, using the actual periodic
angle change at each fixed transverse label. -/
theorem chartStrengthMode_eq_zero_of_exact_QA (m : ℤ) (hm : m ≠ 0)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {w : Transverse}
    (hr : 0 < meridionalRadius w)
    (hC : ∀ t, ContDiffAt ℝ 2 (pairedBoozerChart X) ((0,w),t))
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (hReference : ∀ t : ℝ, X (0,transverseSlice t w) = meridionalRadius w • circleRadial t + w 1 • basisPhi)
    (hQA : ∀ᶠ δ in 𝓝 0, ∀ t : ℝ,
      let b := B (δ,X (δ,transverseSlice t w))
      let b₀ := B (δ,X (δ,transverseSlice 0 w))
      Real.sqrt (b ⬝ᵥ b) = Real.sqrt (b₀ ⬝ᵥ b₀)) :
    let R := fun (v : Transverse) (p : ℝ × ℝ) => geometricChartRadius (pairedBoozerChart X) ((p.1,v),p.2)
    let Z := fun (v : Transverse) (p : ℝ × ℝ) => geometricChartHeight (pairedBoozerChart X) ((p.1,v),p.2)
    chartStrengthMode m B R Z w = 0 := by
  intro R Z
  let chart := pairedBoozerChart X
  let b := fun δ => B (δ,X (δ,transverseSlice 0 w))
  let v := deriv (fun δ => Real.sqrt (b δ ⬝ᵥ b δ)) 0
  have hGeo := (geometricChartCoordinates_of_periodic_cartesian hr hC hPeriodic hReference).2
  have hSlice : Tendsto (fun δ : ℝ => (δ,w)) (𝓝 0) (𝓝 (0,w)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hDerivative (t : ℝ) : deriv (fun δ => measuredLineStrength B (R w) (Z w) δ t) 0 = v := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hSlice.eventually hGeo,hQA] with δ hPosition hw
    let label := periodicAngularInverse (geometricChartAngle chart) ((δ,w),t)
    have hPos : X (δ,transverseSlice label w) = circularLinePosition (R w) (Z w) δ t :=
      (hPosition.2.2 t).2.1
    exact (by simpa only [measuredLineStrength,b,hPos] using hw label)
  unfold chartStrengthMode
  rw [show (fun t => deriv (fun δ => measuredLineStrength B (R w) (Z w) δ t) 0) = fun _ => v from funext hDerivative]
  let A : ToroidalTrace := ContinuousMap.const _ (Complex.ofReal v)
  let : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  rw [← traceMode_eq_geometricAngularMode m (A := A) (f := fun _ => v) (fun _ => rfl),
    fourierCoefficientCLM_apply]
  change fourierCoeff (fun _ : AddCircle (2*Real.pi) => Complex.ofReal v) m = 0
  simp [fourierCoeff_const,hm]

theorem complexDiskTaylor_zero (n : ℕ) : complexDiskTaylor (fun _ => 0) n = 0 := by
  have hReal : diskTaylor (fun _ => 0) n = 0 := by
    simp [diskTaylor,multilinearDiagonalPolynomial]
  change map Complex.ofRealHom (diskTaylor (fun _ => 0) n) +
    C Complex.I * map Complex.ofRealHom (diskTaylor (fun _ => 0) n) = 0
  simp [hReal]

/-- If the measured strength mode vanishes on the transverse neighborhood,
the actual finite Taylor polynomial vanishes in every degree. -/
theorem chartStrengthTaylor_zero_of_local_QA {m : ℤ} {B : ℝ × Vec3 ℝ → Vec3 ℝ}
    {R Z : Transverse → ℝ × ℝ → ℝ} (h : chartStrengthMode m B R Z =ᶠ[𝓝 0] fun _ => 0)
    (n : ℕ) : complexDiskTaylor (chartStrengthMode m B R Z) n = 0 :=
  (complexDiskTaylor_congr h n).trans (complexDiskTaylor_zero n)

/-- The local exact QA implication follows from the physical joint RMS
bound applied to the actual strength Taylor polynomial. -/
theorem vacuumRigidity_of_local_QA_mode {m : ℤ} (hm : 2 ≤ m.natAbs)
    {B : ℝ × Vec3 ℝ → Vec3 ℝ} {R Z : Transverse → ℝ × ℝ → ℝ}
    {F G : ℂ} (hQA : chartStrengthMode m B R Z =ᶠ[𝓝 0] fun _ => 0)
    (hBound : let P := complexDiskTaylor (chartStrengthMode m B R Z) 3
      diskCoeff P 0 0 = 0 → diskCoeff P 1 0 = 0 → diskCoeff P 0 1 = 0 →
      optimalSq ((m : ℝ)^2) F G ≤ rmsSq (quadraticTrace (diskStrengthJet P)) +
        rmsSq (cubicTrace (diskStrengthJet P))) : F = 0 ∧ G = 0 := by
  let P := complexDiskTaylor (chartStrengthMode m B R Z) 3
  have hP : P = 0 := chartStrengthTaylor_zero_of_local_QA hQA 3
  change diskCoeff P 0 0 = 0 → diskCoeff P 1 0 = 0 → diskCoeff P 0 1 = 0 → _ at hBound
  have hZeros (i j : ℕ) : diskCoeff P i j = 0 := by simp [hP,diskCoeff]
  apply vacuumRigidity_of_joint_zeroRms (g := diskStrengthJet P) hm
    (hBound (hZeros 0 0) (hZeros 1 0) (hZeros 0 1))
  · simp [hP,rmsSq,quadraticTrace,diskStrengthJet,diskCoeff]
  · simp [hP,rmsSq,cubicTrace,diskStrengthJet,diskCoeff]

end GarrenBoozer.Vacuum
