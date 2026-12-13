import GarrenBoozer.NearAxis.BoozerProfileAxis
import GarrenBoozer.NearAxis.UniformAmplitude

namespace GarrenBoozer.NearAxis

open Geometry Filter Topology Matrix MvPolynomial Set

/-- The actual Frenet frame at each regular, positive-curvature point
inherits the differentiability used for toroidal shape derivatives. -/
theorem diskAxisFrenetFrame_differentiableAt {chart : Vec3 ℝ → Vec3 ℝ} {φ : ℝ}
    (hChart : ContDiffAt ℝ 4 chart (transverseSlice φ 0))
    (hInv : (fderiv ℝ chart (transverseSlice φ 0)).IsInvertible)
    (hCurv : let v := deriv (curveAxisTangent (diskAxisCurve chart)) φ; 0 < v ⬝ᵥ v)
    (i : Fin 3) :
    DifferentiableAt ℝ
      (fun t => (![curveAxisNormal (diskAxisCurve chart) t,curveAxisBinormal (diskAxisCurve chart) t,
        curveAxisTangent (diskAxisCurve chart) t] : Fin 3 → Vec3 ℝ) i) φ := by
  have hv := diskAxisCurve_positiveSpeed (hChart.differentiableAt (by norm_num)) hInv
  obtain ⟨_,_,_,hT,hN,hB⟩ :=
    curveAxisFrenet_of_contDiff φ (diskAxisCurve_contDiff hChart) hv hCurv
  fin_cases i
  · exact hN.differentiableAt
  · exact hB.differentiableAt
  · exact hT.differentiableAt

/-- The exact equilibrium and the regular disk chart determine the
arclength per unit Boozer toroidal angle from the on-axis covariant
field strength. -/
theorem diskAxisSpeed_of_physicalEquilibrium {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    (B₀ N φ a : ℝ) (hB₀ : 0 < B₀) (ha : 0 < a)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hB : ContinuousAt B (chart (transverseSlice φ 0))) (hb₀ : b (transverseSlice φ 0) ≠ 0)
    (hβ : ContDiffAt ℝ 2 β (transverseSlice φ 0)) (hb : ContDiffAt ℝ 3 b (transverseSlice φ 0))
    (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hInv : ∀ t, (fderiv ℝ chart (transverseSlice t 0)).IsInvertible)
    (hCurv : ∀ t, let v := deriv (curveAxisTangent (diskAxisCurve chart)) t; 0 < v ⬝ᵥ v)
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ∃ χ rad, BoozerEquilibriumAt B chart p b β χ rad ι I G P (transverseSlice φ (r • w)) B₀ N) :
    curveAxisSpeed (diskAxisCurve chart) φ = |G 0 / b (transverseSlice φ 0)| := by
  have hRows := physicalBoozer_geometricJets_of_axisChart (P := P)
    B₀ N φ a hB₀ ha hι hI hG hB hb₀ hβ hb hChart hInv hCurv hTube
  exact diskAxisSpeed_of_metricTargetJet ι I G β b B₀ N φ a
    (hChart φ) (hInv φ) (hCurv φ) hb₀ hRows.2.1

/-- The exact pointwise formula determines the value of any uniform
trace representing the speed, including at every quotient angle. -/
theorem uniformAxisSpeed_of_actual_evaluation {T : ℝ} [Fact (0 < T)]
    {s : Set ℝ} {δ₀ : ℝ} (hs : IsOpen s) (hδ₀ : δ₀ ∈ s)
    {X : ℝ → Vec3 ℝ → Vec3 ℝ} {G : ℝ → ℝ → ℝ} {strength₀ : ℝ → ℝ}
    (L : uniformTraceFunctions (X := AddCircle T) δ₀)
    (hEval : ∀ δ ∈ s, ∀ φ : ℝ,
      parameterTraceEvaluation δ₀ δ (φ : AddCircle T) L =
        (curveAxisSpeed (diskAxisCurve (X δ)) φ : ℂ))
    (hSpeed : ∀ δ ∈ s, ∀ φ : ℝ,
      curveAxisSpeed (diskAxisCurve (X δ)) φ = |G δ 0 / strength₀ δ|) :
    (∀ δ ∈ s, ∀ θ : AddCircle T, L.val δ θ = (|G δ 0 / strength₀ δ| : ℝ)) ∧
      ∀ᶠ δ in 𝓝 δ₀, ∀ θ : AddCircle T, L.val δ θ = L.val δ 0 := by
  have hAt (δ : ℝ) (hδ : δ ∈ s) (θ : AddCircle T) :
      L.val δ θ = (|G δ 0 / strength₀ δ| : ℝ) := by
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
    change parameterTraceEvaluation δ₀ δ (φ : AddCircle T) L = _
    rw [hEval δ hδ φ,hSpeed δ hδ φ]
  have hNear : ∀ᶠ δ in 𝓝 δ₀, δ ∈ s := hs.mem_nhds hδ₀
  exact ⟨hAt,hNear.mono (fun δ hδ θ => (hAt δ hδ θ).trans (hAt δ hδ 0).symm)⟩

/-- The original physical data of the compact Boozer family force the
speed trace to be angularly constant on the whole parameter region.
All regularity and profile inputs are shared with the raw geometric
row theorem. -/
theorem physicalAngularAxisSpeed_of_compactFamily
    {T : ℝ} [Fact (0 < T)] {s : Set ℝ} {δ₀ : ℝ} (hs : IsOpen s) (hδ₀ : δ₀ ∈ s)
    {X B : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ strength₀ : ℝ → ℝ} {N a : ℝ}
    (ha : 0 < a) (hB₀pos : ∀ δ ∈ s, 0 < B₀ δ)
    (hChart : ∀ δ ∈ s, ∀ φ, ContDiffAt ℝ 4 (X δ) (transverseSlice φ 0))
    (hInv : ∀ δ ∈ s, ∀ φ, (fderiv ℝ (X δ) (transverseSlice φ 0)).IsInvertible)
    (hCurv : ∀ δ ∈ s, ∀ φ, let v := deriv (curveAxisTangent (diskAxisCurve (X δ))) φ; 0 < v ⬝ᵥ v)
    (hB : ∀ δ ∈ s, ∀ φ, ContinuousAt (B δ) (X δ (transverseSlice φ 0)))
    (hStrength : ∀ δ ∈ s, ∀ φ : ℝ, b δ (transverseSlice φ 0) = strength₀ δ)
    (hStrengthNZ : ∀ δ ∈ s, strength₀ δ ≠ 0)
    (hβ : ∀ δ ∈ s, ∀ φ, ContDiffAt ℝ 2 (β δ) (transverseSlice φ 0))
    (hb : ∀ δ ∈ s, ∀ φ, ContDiffAt ℝ 3 (b δ) (transverseSlice φ 0))
    (hι : ∀ δ ∈ s, ContDiffOn ℝ 1 (ι δ) (Icc 0 (B₀ δ*a/2)))
    (hI : ∀ δ ∈ s, ContDiffOn ℝ 2 (I δ) (Icc 0 (B₀ δ*a/2)))
    (hG : ∀ δ ∈ s, ContDiffOn ℝ 2 (G δ) (Icc 0 (B₀ δ*a/2)))
    (hTube : ∀ δ ∈ s, ∀ φ : ℝ, ∀ w : Transverse, w ≠ 0 →
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∃ χ rad,
        BoozerEquilibriumAt (B δ) (X δ) (p δ) (b δ) (β δ) χ rad (ι δ) (I δ) (G δ) (P δ)
          (transverseSlice φ (r • w)) (B₀ δ) N)
    (L : uniformTraceFunctions (X := AddCircle T) δ₀)
    (hEval : ∀ δ ∈ s, ∀ φ : ℝ,
      parameterTraceEvaluation δ₀ δ (φ : AddCircle T) L =
        (curveAxisSpeed (diskAxisCurve (X δ)) φ : ℂ)) :
    (∀ δ ∈ s, ∀ φ : ℝ, curveAxisSpeed (diskAxisCurve (X δ)) φ = |G δ 0 / strength₀ δ|) ∧
      (∀ δ ∈ s, ∀ θ : AddCircle T, L.val δ θ = (|G δ 0 / strength₀ δ| : ℝ)) ∧
      ∀ᶠ δ in 𝓝 δ₀, ∀ θ : AddCircle T, L.val δ θ = L.val δ 0 := by
  have hSpeed (δ : ℝ) (hδ : δ ∈ s) (φ : ℝ) :
      curveAxisSpeed (diskAxisCurve (X δ)) φ = |G δ 0 / strength₀ δ| := by
    have hNZ : b δ (transverseSlice φ 0) ≠ 0 := hStrength δ hδ φ ▸ hStrengthNZ δ hδ
    have h := diskAxisSpeed_of_physicalEquilibrium
      (B₀ δ) N φ a (hB₀pos δ hδ) ha (hι δ hδ) (hI δ hδ) (hG δ hδ)
      (hB δ hδ φ) hNZ (hβ δ hδ φ) (hb δ hδ φ) (hChart δ hδ) (hInv δ hδ)
      (hCurv δ hδ) (hTube δ hδ φ)
    rwa [hStrength δ hδ φ] at h
  exact ⟨hSpeed,uniformAxisSpeed_of_actual_evaluation hs hδ₀ L hEval hSpeed⟩

/-- A flux-profile pitch has angularly constant evaluations in the
uniform trace ring. -/
theorem uniformPitch_evaluation_angleIndependent {T : ℝ} [Fact (0 < T)]
    {δ₀ : ℝ} {ι : ℝ → ℝ → ℝ} {B₀ : ℝ → ℝ} {N a : ℝ}
    (W : DiskPolynomial (uniformTraceFunctions (X := AddCircle T) δ₀))
    (hEval : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : AddCircle T)) W =
        MvPolynomial.map Complex.ofRealHom (boozerPitchTaylor (ι δ) (B₀ δ) N a)) :
    ∀ᶠ δ in 𝓝 δ₀, ∀ θ : AddCircle T,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ θ) W =
        MvPolynomial.map (parameterTraceEvaluation δ₀ δ 0) W := by
  filter_upwards [hEval] with δ hδ θ
  obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact (hδ φ).trans (hδ 0).symm

/-- Angularly constant physical strength and radial covector jets give
angularly constant evaluations of all four geometric target traces. -/
theorem uniformGeometricTargets_evaluation_angleIndependent {T : ℝ} [Fact (0 < T)]
    {δ₀ : ℝ} {ι I G : ℝ → ℝ → ℝ} {β b : ℝ → Vec3 ℝ → ℝ} {B₀ : ℝ → ℝ} {a : ℝ}
    (R : Fin 4 → DiskPolynomial (uniformTraceFunctions (X := AddCircle T) δ₀))
    (hEval : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ, ∀ j,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : AddCircle T)) (R j) =
        MvPolynomial.map Complex.ofRealHom
          (boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) φ a j))
    (hβ : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      diskTaylor (β δ ∘ transverseSlice φ) 2 = diskTaylor (β δ ∘ transverseSlice 0) 2)
    (hb : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      diskTaylor (b δ ∘ transverseSlice φ) 3 = diskTaylor (b δ ∘ transverseSlice 0) 3) :
    ∀ j, ∀ᶠ δ in 𝓝 δ₀, ∀ θ : AddCircle T,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ θ) (R j) =
        MvPolynomial.map (parameterTraceEvaluation δ₀ δ 0) (R j) := by
  intro j
  filter_upwards [hEval,hβ,hb] with δ hδ hβδ hbδ θ
  obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [show (0 : AddCircle T) = ((0 : ℝ) : AddCircle T) from rfl,hδ φ j,hδ 0 j]
  simp only [boozerGeometricTargetsTaylor,hβδ φ,hbδ φ]

end GarrenBoozer.NearAxis
