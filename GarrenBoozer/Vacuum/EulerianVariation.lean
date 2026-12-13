import GarrenBoozer.Geometry.MHD
import GarrenBoozer.Geometry.CircularAxis
import GarrenBoozer.Vacuum.LinearizedLabels
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Variation of the Euclidean vacuum equations at fixed physical position. -/

namespace GarrenBoozer.Vacuum
open Geometry Filter Matrix
open scoped Topology

noncomputable section

/-- The parameter derivative at zero of a family on a fixed coordinate space. -/
def familyVariation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : ℝ × E → F) (p : E) : F :=
  fderiv ℝ B (0,p) (1,0)

/-- The variation at equilibrium parameter zero in fixed Euclidean coordinates. -/
def eulerianVariation (B : ℝ × Vec3 ℝ → Vec3 ℝ) (p : Vec3 ℝ) : Vec3 ℝ :=
  familyVariation B p

private theorem hasFDerivAt_spatialSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (p : E) :
    HasFDerivAt (fun q : E => (δ,q)) (ContinuousLinearMap.inr ℝ ℝ E) p := by
  simpa using ((ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt
    (x := p)).const_add (δ,0)

private theorem hasDerivAt_parameterSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (p : E) :
    HasDerivAt (fun ε : ℝ => (ε,p)) ((1 : ℝ), (0 : E)) δ := by
  simpa using (((ContinuousLinearMap.inl ℝ ℝ E).hasFDerivAt
    (x := δ)).add_const (0,p)).hasDerivAt

theorem hasDerivAt_eulerianVariation {B : ℝ × Vec3 ℝ → Vec3 ℝ} {p : Vec3 ℝ}
    (hB : DifferentiableAt ℝ B (0,p)) :
    HasDerivAt (fun δ => B (δ,p)) (eulerianVariation B p) 0 :=
  hB.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_parameterSlice 0 p)

theorem hasDerivAt_familyVariation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ℝ × E → F} {p : E}
    (hB : DifferentiableAt ℝ B (0,p)) :
    HasDerivAt (fun δ => B (δ,p)) (familyVariation B p) 0 :=
  hB.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_parameterSlice 0 p)

private theorem fderiv_spatialSlice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ℝ × E → F} {δ : ℝ} {p : E}
    (hB : DifferentiableAt ℝ B (δ,p)) (v : E) :
    fderiv ℝ (fun q => B (δ,q)) p v = fderiv ℝ B (δ,p) (0,v) := by
  erw [(hB.hasFDerivAt.comp p (hasFDerivAt_spatialSlice δ p)).fderiv]
  rfl

private theorem fderiv_familyVariation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ℝ × E → F} {p : E}
    (hB : ContDiffAt ℝ 2 B (0,p)) (v : E) :
    fderiv ℝ (familyVariation B) p v =
      fderiv ℝ (fderiv ℝ B) (0,p) (0,v) (1,0) := by
  let L := ContinuousLinearMap.apply ℝ F ((1 : ℝ),(0 : E))
  have hdiff : DifferentiableAt ℝ (fderiv ℝ B) (0,p) :=
    (hB.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
  have h := ((L.hasFDerivAt.comp (0,p) hdiff.hasFDerivAt).comp p
    (hasFDerivAt_spatialSlice 0 p)).fderiv
  change fderiv ℝ (familyVariation B) p = _ at h
  rw [h]
  rfl

/-- Parameter differentiation of a directional derivative commutes with
the directional derivative of the family variation. The exchange uses C². -/
theorem hasDerivAt_familyDirectionalDerivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ℝ × E → F} {p : E}
    (hB : ContDiffAt ℝ 2 B (0,p)) (v : E) :
    HasDerivAt (fun δ => fderiv ℝ (fun q => B (δ,q)) p v)
      (fderiv ℝ (familyVariation B) p v) 0 := by
  let L := ContinuousLinearMap.apply ℝ F ((0 : ℝ),v)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ B) (0,p) :=
    (hB.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
  have h := (L.hasFDerivAt.comp (0,p) hdiff.hasFDerivAt).comp_hasDerivAt 0
    (hasDerivAt_parameterSlice 0 p)
  have hSym := (hB.isSymmSndFDerivAt (by simp)).eq ((1 : ℝ),(0 : E)) (0,v)
  rw [fderiv_familyVariation hB, ← hSym]
  have hfin : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    change (((2 : ℕ∞) : WithTop ℕ∞)) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact fun h => ENat.natCast_ne_top 2 (WithTop.coe_injective h)
  have hNear : ∀ᶠ δ : ℝ in 𝓝 0, ContDiffAt ℝ 2 B (δ,p) :=
    (hasDerivAt_parameterSlice 0 p).continuousAt.tendsto.eventually (hB.eventually hfin)
  apply h.congr_of_eventuallyEq
  filter_upwards [hNear] with δ hδ
  exact fderiv_spatialSlice (hδ.differentiableAt (by norm_num)) v

/-- The Euclidean specialization of the directional derivative exchange. -/
theorem hasDerivAt_spatialDerivative {B : ℝ × Vec3 ℝ → Vec3 ℝ} {p : Vec3 ℝ}
    (hB : ContDiffAt ℝ 2 B (0,p)) (v : Vec3 ℝ) :
    HasDerivAt (fun δ => fderiv ℝ (fun q => B (δ,q)) p v)
      (fderiv ℝ (eulerianVariation B) p v) 0 :=
  hasDerivAt_familyDirectionalDerivative hB v

theorem familyVariation_differentiable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ℝ × E → F} {p : E}
    (hB : ContDiffAt ℝ 2 B (0,p)) : DifferentiableAt ℝ (familyVariation B) p := by
  have hD : DifferentiableAt ℝ (fderiv ℝ B) (0,p) :=
    (hB.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
  have h := (hD.hasFDerivAt.comp p (hasFDerivAt_spatialSlice 0 p)).differentiableAt
  change DifferentiableAt ℝ (fun q : E => fderiv ℝ B (0,q)) p at h
  exact h.clm_apply (differentiableAt_const ((1 : ℝ),(0 : E)))

/-- The Eulerian variation of a C² family of vacuum fields is curl free
and divergence free at the reference physical point. -/
theorem vacuumEulerianVariation {B : ℝ × Vec3 ℝ → Vec3 ℝ} {p : Vec3 ℝ}
    (hB : ContDiffAt ℝ 2 B (0,p))
    (hVac : ∀ᶠ δ : ℝ in 𝓝 0, curl (fun q => B (δ,q)) p = 0 ∧
      divergence (fun q => B (δ,q)) p = 0) :
    curl (eulerianVariation B) p = 0 ∧ divergence (eulerianVariation B) p = 0 := by
  have hD (v : Vec3 ℝ) (i : Fin 3) :
      HasDerivAt (fun δ => fderiv ℝ (fun q => B (δ,q)) p v i)
        (fderiv ℝ (eulerianVariation B) p v i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_spatialDerivative hB v)
  have hZero {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) (h0 : f =ᶠ[𝓝 0] 0) : a = 0 := by
    rw [← h.deriv, h0.deriv_eq]
    simp
  have h₀ : fderiv ℝ (eulerianVariation B) p basisV 2 -
      fderiv ℝ (eulerianVariation B) p basisPhi 1 = 0 :=
    hZero ((hD basisV 2).sub (hD basisPhi 1)) (hVac.mono (fun _ hv => congrFun hv.1 0))
  have h₁ : fderiv ℝ (eulerianVariation B) p basisPhi 0 -
      fderiv ℝ (eulerianVariation B) p basisU 2 = 0 :=
    hZero ((hD basisPhi 0).sub (hD basisU 2)) (hVac.mono (fun _ hv => congrFun hv.1 1))
  have h₂ : fderiv ℝ (eulerianVariation B) p basisU 1 -
      fderiv ℝ (eulerianVariation B) p basisV 0 = 0 :=
    hZero ((hD basisU 1).sub (hD basisV 0)) (hVac.mono (fun _ hv => congrFun hv.1 2))
  have hv := hZero (((hD basisU 0).add (hD basisV 1)).add (hD basisPhi 2))
    (hVac.mono (fun _ h => h.2))
  refine ⟨?_, hv⟩
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private def pairingCLM (e : Vec3 ℝ) : Vec3 ℝ →L[ℝ] ℝ :=
  ∑ i : Fin 3, e i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

private theorem pairingCLM_apply (e v : Vec3 ℝ) : pairingCLM e v = v ⬝ᵥ e := by
  simp [pairingCLM, dotProduct, mul_comm]

/-- A moving-position component has the Eulerian derivative plus the
derivative from evaluating the reference field along the moving path. -/
theorem projectedVariation_with_base_derivative
    {B : ℝ × Vec3 ℝ → Vec3 ℝ} {q : ℝ → Vec3 ℝ} (e : Vec3 ℝ)
    (hB : DifferentiableAt ℝ B (0,q 0)) (hq : DifferentiableAt ℝ q 0)
    {cBase : ℝ} (hBase : HasDerivAt (fun δ => B (0,q δ) ⬝ᵥ e) cBase 0) :
    HasDerivAt (fun δ => B (δ,q δ) ⬝ᵥ e) (eulerianVariation B (q 0) ⬝ᵥ e + cBase) 0 := by
  let L := pairingCLM e
  let q' := deriv q 0
  let c := fderiv ℝ B (0,q 0)
  have hMoving : HasDerivAt (fun δ : ℝ => (δ,q δ)) ((1 : ℝ),q') 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).prodMk hq.hasDerivAt
  have hStationary : HasDerivAt (fun δ : ℝ => ((0 : ℝ),q δ)) ((0 : ℝ),q') 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hq.hasDerivAt
  have hAux := (L.hasFDerivAt.comp (0,q 0) hB.hasFDerivAt)
  have hD0 : HasDerivAt (fun δ => B (0,q δ) ⬝ᵥ e) (L (c (0,q'))) 0 := by
    have he : (fun δ => B (0,q δ) ⬝ᵥ e) = (L ∘ B) ∘ (fun δ : ℝ => (0,q δ)) := by
      funext δ
      exact (pairingCLM_apply e (B (0,q δ))).symm
    rw [he]
    exact hAux.comp_hasDerivAt 0 hStationary
  have hz : L (c (0,q')) = cBase := hD0.deriv.symm.trans hBase.deriv
  have hD : HasDerivAt (fun δ => B (δ,q δ) ⬝ᵥ e) (L (c (1,q'))) 0 := by
    have he : (fun δ => B (δ,q δ) ⬝ᵥ e) = (L ∘ B) ∘ (fun δ : ℝ => (δ,q δ)) := by
      funext δ
      exact (pairingCLM_apply e (B (δ,q δ))).symm
    rw [he]
    exact hAux.comp_hasDerivAt 0 hMoving
  have he : L (c (1,q')) = eulerianVariation B (q 0) ⬝ᵥ e + cBase := by
    rw [show ((1 : ℝ),q') = ((1 : ℝ),(0 : Vec3 ℝ)) + (0,q') by simp,
      map_add, map_add, hz, pairingCLM_apply]
    rfl
  exact hD.congr_deriv he

/-- In a field component which vanishes along the reference path, its
moving-label first variation equals its Eulerian first variation. -/
theorem projectedVariation_of_stationary_zero
    {B : ℝ × Vec3 ℝ → Vec3 ℝ} {q : ℝ → Vec3 ℝ} (e : Vec3 ℝ)
    (hB : DifferentiableAt ℝ B (0,q 0)) (hq : DifferentiableAt ℝ q 0)
    (hBase : (fun δ => B (0,q δ) ⬝ᵥ e) =ᶠ[𝓝 0] 0) :
    HasDerivAt (fun δ => B (δ,q δ) ⬝ᵥ e) (eulerianVariation B (q 0) ⬝ᵥ e) 0 := by
  simpa only [add_zero] using projectedVariation_with_base_derivative e hB hq
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hBase)

/-- Linearization of the geometric-angle field-line equation for one
meridional coordinate. It applies to an axis or to any unperturbed circular
field line at positive radius. -/
theorem vacuumLineProjection_variation
    {B : ℝ × Vec3 ℝ → Vec3 ℝ} {q : ℝ → Vec3 ℝ} {X : ℝ × ℝ → ℝ}
    {ρ : ℝ → ℝ} {t : ℝ} (e eToroidal : Vec3 ℝ)
    (hB : DifferentiableAt ℝ B (0,q 0)) (hq : DifferentiableAt ℝ q 0)
    (hX : ContDiffAt ℝ 2 X (0,t)) (hρ : DifferentiableAt ℝ ρ 0) (hρ0 : ρ 0 ≠ 0)
    (hBase : (fun δ => B (0,q δ) ⬝ᵥ e) =ᶠ[𝓝 0] 0)
    (hToroidal : B (0,q 0) ⬝ᵥ eToroidal = (ρ 0)⁻¹)
    (hLine : (fun δ => deriv (fun s => X (δ,s)) t) =ᶠ[𝓝 0]
      fun δ => ρ δ * (B (δ,q δ) ⬝ᵥ e) / (B (δ,q δ) ⬝ᵥ eToroidal)) :
    deriv (familyVariation X) t = (ρ 0)^2 * (eulerianVariation B (q 0) ⬝ᵥ e) := by
  let f := fun δ => B (δ,q δ) ⬝ᵥ e
  let g := fun δ => B (δ,q δ) ⬝ᵥ eToroidal
  have hf : HasDerivAt f (eulerianVariation B (q 0) ⬝ᵥ e) 0 :=
    projectedVariation_of_stationary_zero e hB hq hBase
  have hf0 : f 0 = 0 := hBase.self_of_nhds
  have hg0 : g 0 = (ρ 0)⁻¹ := hToroidal
  have hg : DifferentiableAt ℝ g 0 := by
    have hp : DifferentiableAt ℝ (fun δ : ℝ => (δ,q δ)) 0 :=
      differentiableAt_id.prodMk hq
    have he : g = (pairingCLM eToroidal) ∘ B ∘ (fun δ : ℝ => (δ,q δ)) := by
      funext δ
      exact (pairingCLM_apply eToroidal (B (δ,q δ))).symm
    rw [he]
    exact (pairingCLM eToroidal).differentiableAt.comp 0 (hB.comp 0 hp)
  have hg_ne : g 0 ≠ 0 := by rw [hg0]; exact inv_ne_zero hρ0
  have hD := (hρ.hasDerivAt.mul hf).div hg.hasDerivAt hg_ne
  have hd : HasDerivAt (fun δ => ρ δ * f δ / g δ)
      ((ρ 0)^2 * (eulerianVariation B (q 0) ⬝ᵥ e)) 0 := by
    convert hD using 1
    simp only [Pi.mul_apply, hf0, hg0, mul_zero, zero_add]
    field_simp
    ring
  have hMixed := hasDerivAt_familyDirectionalDerivative hX (1 : ℝ)
  simp only [fderiv_apply_one_eq_deriv] at hMixed
  exact hMixed.deriv.symm.trans (hd.congr_of_eventuallyEq hLine).deriv

/-- Position of a line in the real geometric angular lift. -/
def circularLinePosition (R Z : ℝ × ℝ → ℝ) (δ t : ℝ) : Vec3 ℝ :=
  R (δ,t) • circleRadial t + Z (δ,t) • basisPhi

private def lineFrame (t : ℝ) (j : Fin 3) : Vec3 ℝ :=
  ![circleRadial t, basisPhi, circleTangent t] j

private theorem lineFrame_dot (t : ℝ) (i j : Fin 3) :
    lineFrame t i ⬝ᵥ lineFrame t j = if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [lineFrame, circleRadial, circleTangent, basisPhi, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

private theorem hasDerivAt_circularLinePosition {R Z : ℝ × ℝ → ℝ} {δ t : ℝ}
    (hR : DifferentiableAt ℝ (fun s => R (δ,s)) t)
    (hZ : DifferentiableAt ℝ (fun s => Z (δ,s)) t) :
    HasDerivAt (circularLinePosition R Z δ)
      (deriv (fun s => R (δ,s)) t • circleRadial t + R (δ,t) • circleTangent t +
        deriv (fun s => Z (δ,s)) t • basisPhi) t := by
  have he : cylindricalVector (fun s => R (δ,s)) (fun _ => 0)
      (fun s => Z (δ,s)) = circularLinePosition R Z δ := by
    funext s
    simp [circularLinePosition, cylindricalVector]
  rw [← he]
  simpa only [sub_zero, zero_add] using
    hasDerivAt_cylindricalVector hR.hasDerivAt (hasDerivAt_const t (0 : ℝ)) hZ.hasDerivAt

private theorem circularLinePosition_tangency_quotients {R Z : ℝ × ℝ → ℝ} {δ t χ : ℝ}
    {b : Vec3 ℝ}
    (hR : DifferentiableAt ℝ (fun s => R (δ,s)) t)
    (hZ : DifferentiableAt ℝ (fun s => Z (δ,s)) t)
    (hφ : b ⬝ᵥ circleTangent t ≠ 0)
    (ht : deriv (circularLinePosition R Z δ) t = χ • b) :
    deriv (fun s => R (δ,s)) t = R (δ,t) * (b ⬝ᵥ circleRadial t) / (b ⬝ᵥ circleTangent t) ∧
      deriv (fun s => Z (δ,s)) t = R (δ,t) * (b ⬝ᵥ basisPhi) / (b ⬝ᵥ circleTangent t) := by
  have hd := (hasDerivAt_circularLinePosition hR hZ).deriv
  rw [ht] at hd
  have hc (j : Fin 3) := congrArg (fun v : Vec3 ℝ => v ⬝ᵥ lineFrame t j) hd
  have hc' (j : Fin 3) :
      χ * (b ⬝ᵥ lineFrame t j) =
        deriv (fun s => R (δ,s)) t * (lineFrame t 0 ⬝ᵥ lineFrame t j) +
          R (δ,t) * (lineFrame t 2 ⬝ᵥ lineFrame t j) +
          deriv (fun s => Z (δ,s)) t * (lineFrame t 1 ⬝ᵥ lineFrame t j) := by
    change _ = deriv (fun s => R (δ,s)) t * (circleRadial t ⬝ᵥ lineFrame t j) +
          R (δ,t) * (circleTangent t ⬝ᵥ lineFrame t j) +
          deriv (fun s => Z (δ,s)) t * (basisPhi ⬝ᵥ lineFrame t j)
    simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using hc j
  have eqR := hc' 0
  have eqZ := hc' 1
  have eqPhi := hc' 2
  norm_num only [lineFrame_dot, Fin.isValue, Fin.zero_eta, mul_one, mul_zero, zero_add,
    add_zero] at eqR eqZ eqPhi
  have hχ : χ = R (δ,t) / (b ⬝ᵥ circleTangent t) := by
    apply (eq_div_iff hφ).2
    simpa [lineFrame_dot, lineFrame] using eqPhi
  constructor
  · have he : χ * (b ⬝ᵥ circleRadial t) = deriv (fun s => R (δ,s)) t := by
      simpa [lineFrame_dot, lineFrame] using eqR
    rw [← he, hχ]
    ring
  · have he : χ * (b ⬝ᵥ basisPhi) = deriv (fun s => Z (δ,s)) t := by
      simpa [lineFrame_dot, lineFrame] using eqZ
    rw [← he, hχ]
    ring

set_option maxHeartbeats 500000 in
/-- The meridional displacement equations derived from exact tangency of
a perturbed magnetic line to the field and the purely toroidal reference
field, at a fixed geometric angle. -/
theorem vacuumLineDisplacements_of_tangency {B : ℝ × Vec3 ℝ → Vec3 ℝ}
    {R Z : ℝ × ℝ → ℝ} (t : ℝ)
    (hR : ContDiffAt ℝ 2 R (0,t)) (hZ : ContDiffAt ℝ 2 Z (0,t))
    (hρ0 : R (0,t) ≠ 0)
    (hB : DifferentiableAt ℝ B (0,circularLinePosition R Z 0 t))
    (hBase : ∀ᶠ δ in 𝓝 0, B (0,circularLinePosition R Z δ t) =
      (R (δ,t))⁻¹ • circleTangent t)
    (hTangency : ∀ᶠ δ in 𝓝 0, ∃ χ : ℝ, deriv (circularLinePosition R Z δ) t =
      χ • B (δ,circularLinePosition R Z δ t)) :
    deriv (familyVariation R) t =
      R (0,t)^2 * (eulerianVariation B (circularLinePosition R Z 0 t) ⬝ᵥ circleRadial t) ∧
    deriv (familyVariation Z) t =
      R (0,t)^2 * (eulerianVariation B (circularLinePosition R Z 0 t) ⬝ᵥ basisPhi) := by
  let q := fun δ => circularLinePosition R Z δ t
  let ρ := fun δ => R (δ,t)
  have hρ : DifferentiableAt ℝ ρ 0 :=
    ((hR.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_parameterSlice 0 t)).differentiableAt
  have hζ : DifferentiableAt ℝ (fun δ => Z (δ,t)) 0 :=
    ((hZ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_parameterSlice 0 t)).differentiableAt
  have hq : DifferentiableAt ℝ q 0 :=
    (hρ.smul_const (circleRadial t)).add (hζ.smul_const (basisPhi : Vec3 ℝ))
  have hbase (i : Fin 2) : (fun δ => B (0,q δ) ⬝ᵥ lineFrame t i.castSucc) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hBase] with δ hb
    change B (0,circularLinePosition R Z δ t) ⬝ᵥ lineFrame t i.castSucc = 0
    rw [hb]
    change (R (δ,t))⁻¹ • lineFrame t 2 ⬝ᵥ lineFrame t i.castSucc = 0
    rw [smul_dotProduct, lineFrame_dot]
    fin_cases i <;> norm_num
  have hbaseφ : B (0,q 0) ⬝ᵥ circleTangent t = (ρ 0)⁻¹ := by
    change B (0,circularLinePosition R Z 0 t) ⬝ᵥ lineFrame t 2 = _
    rw [hBase.self_of_nhds]
    change (ρ 0)⁻¹ • lineFrame t 2 ⬝ᵥ lineFrame t 2 = _
    simp [smul_dotProduct, lineFrame_dot]
  have hphi : ∀ᶠ δ in 𝓝 0, B (δ,q δ) ⬝ᵥ circleTangent t ≠ 0 := by
    let L := pairingCLM (circleTangent t)
    have hp : ContinuousAt (fun δ : ℝ => (δ,q δ)) 0 := continuousAt_id.prodMk hq.continuousAt
    have hB0 : ContinuousAt B ((fun δ : ℝ => (δ,q δ)) 0) := hB.continuousAt
    have hBc : ContinuousAt (B ∘ (fun δ : ℝ => (δ,q δ))) 0 :=
      ContinuousAt.comp (f := fun δ : ℝ => (δ,q δ)) (x := (0 : ℝ)) hB0 hp
    have hF : ContinuousAt (L ∘ B ∘ (fun δ : ℝ => (δ,q δ))) 0 :=
      L.continuous.continuousAt.comp hBc
    have he : (fun δ => B (δ,q δ) ⬝ᵥ circleTangent t) = L ∘ B ∘ (fun δ : ℝ => (δ,q δ)) := by
      funext δ
      exact (pairingCLM_apply (circleTangent t) (B (δ,q δ))).symm
    have hn : (L ∘ B ∘ (fun δ : ℝ => (δ,q δ))) 0 ≠ 0 := by
      rw [← he]
      change B (0,q 0) ⬝ᵥ circleTangent t ≠ 0
      rw [hbaseφ]
      exact inv_ne_zero hρ0
    filter_upwards [hF.eventually_ne hn] with δ hd
    exact fun hz => hd ((congrFun he δ).symm.trans hz)
  have hNear (f : ℝ × ℝ → ℝ) (hf : ContDiffAt ℝ 2 f (0,t)) :
      ∀ᶠ δ in 𝓝 0, DifferentiableAt ℝ (fun s => f (δ,s)) t := by
    have hfin : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      fun h => ENat.natCast_ne_top 2 (WithTop.coe_injective h)
    have hn : ∀ᶠ δ : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (δ,t) :=
      (hasDerivAt_parameterSlice 0 t).continuousAt.tendsto.eventually (hf.eventually hfin)
    exact hn.mono (fun δ hδ =>
      ((hδ.differentiableAt (by norm_num)).hasFDerivAt.comp t
        (hasFDerivAt_spatialSlice δ t)).differentiableAt)
  have heqs : ∀ᶠ δ in 𝓝 0,
      deriv (fun s => R (δ,s)) t = ρ δ * (B (δ,q δ) ⬝ᵥ circleRadial t) / (B (δ,q δ) ⬝ᵥ circleTangent t) ∧
      deriv (fun s => Z (δ,s)) t = ρ δ * (B (δ,q δ) ⬝ᵥ basisPhi) / (B (δ,q δ) ⬝ᵥ circleTangent t) := by
    filter_upwards [hNear R hR,hNear Z hZ,hphi,hTangency] with δ hRδ hZδ hφδ hTδ
    obtain ⟨χ,hχ⟩ := hTδ
    exact circularLinePosition_tangency_quotients hRδ hZδ hφδ hχ
  exact ⟨vacuumLineProjection_variation (B := B) (q := q) (X := R) (ρ := ρ) (t := t)
      (circleRadial t) (circleTangent t) hB hq hR hρ hρ0 (hbase 0) hbaseφ (heqs.mono (fun _ h => h.1)),
    vacuumLineProjection_variation (B := B) (q := q) (X := Z) (ρ := ρ) (t := t)
      basisPhi (circleTangent t) hB hq hZ hρ hρ0 (hbase 1) hbaseφ (heqs.mono (fun _ h => h.2))⟩

private theorem euclideanSquare_poloidalFrame (v : Vec3 ℝ) (t : ℝ) :
    v ⬝ᵥ v = (v ⬝ᵥ lineFrame t 0)^2 + (v ⬝ᵥ lineFrame t 1)^2 + (v ⬝ᵥ lineFrame t 2)^2 := by
  simp [lineFrame, circleRadial, circleTangent, basisPhi, dotProduct, Fin.sum_univ_three]
  linear_combination -((v 0)^2 + (v 1)^2) * Real.sin_sq_add_cos_sq t

/-- The first derivative of the Euclidean field strength measured along
a moving cylindrical label. The Eulerian strength derivative is the
toroidal component of the Eulerian field variation. The remaining term
is the derivative of the background 1/R along the radial motion. -/
theorem strengthVariation_of_toroidal_reference {B : ℝ × Vec3 ℝ → Vec3 ℝ}
    {q : ℝ → Vec3 ℝ} {R : ℝ → ℝ} (t : ℝ)
    (hB : DifferentiableAt ℝ B (0,q 0)) (hq : DifferentiableAt ℝ q 0)
    (hR : DifferentiableAt ℝ R 0) (hPos : 0 < R 0)
    (hBase : ∀ᶠ δ in 𝓝 0, B (0,q δ) = (R δ)⁻¹ • circleTangent t) :
    HasDerivAt (fun δ => Real.sqrt (B (δ,q δ) ⬝ᵥ B (δ,q δ)))
      ((eulerianVariation B (q 0) ⬝ᵥ circleTangent t) - deriv R 0/(R 0)^2) 0 := by
  let field := fun δ => B (δ,q δ)
  have hbase0 (i : Fin 2) :
      (fun δ => B (0,q δ) ⬝ᵥ lineFrame t i.castSucc) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hBase] with δ hb
    rw [hb]
    change (R δ)⁻¹ • lineFrame t 2 ⬝ᵥ lineFrame t i.castSucc = 0
    rw [smul_dotProduct, lineFrame_dot]
    fin_cases i <;> norm_num
  have hBaseφ : (fun δ => B (0,q δ) ⬝ᵥ lineFrame t 2) =ᶠ[𝓝 0] fun δ => (R δ)⁻¹ := by
    filter_upwards [hBase] with δ hb
    rw [hb]
    change (R δ)⁻¹ • lineFrame t 2 ⬝ᵥ lineFrame t 2 = _
    simp [lineFrame_dot, smul_dotProduct]
  have hRder := (hR.hasDerivAt.inv hPos.ne').congr_of_eventuallyEq hBaseφ
  have hval (i : Fin 2) : field 0 ⬝ᵥ lineFrame t i.castSucc = 0 := (hbase0 i).self_of_nhds
  have hp : 0 < field 0 ⬝ᵥ lineFrame t 2 := by
    change 0 < B (0,q 0) ⬝ᵥ lineFrame t 2
    have he : B (0,q 0) ⬝ᵥ lineFrame t 2 = (R 0)⁻¹ := hBaseφ.self_of_nhds
    rw [he]
    exact inv_pos.mpr hPos
  have hφ := projectedVariation_with_base_derivative (lineFrame t 2) hB hq hRder
  have h := strength_firstVariation
    (projectedVariation_of_stationary_zero (lineFrame t 0) hB hq (hbase0 0))
    (projectedVariation_of_stationary_zero (lineFrame t 1) hB hq (hbase0 1))
    hφ (hval 0) (hval 1) hp
  have he : (fun δ => Real.sqrt (field δ ⬝ᵥ field δ)) =
      fun δ => Real.sqrt ((field δ ⬝ᵥ lineFrame t 0)^2 + (field δ ⬝ᵥ lineFrame t 1)^2 +
        (field δ ⬝ᵥ lineFrame t 2)^2) := funext (fun δ =>
    congrArg Real.sqrt (euclideanSquare_poloidalFrame (field δ) t))
  change HasDerivAt (fun δ => Real.sqrt (field δ ⬝ᵥ field δ)) _ 0
  rw [he]
  simpa [field, lineFrame, sub_eq_add_neg, neg_div] using h

end
end GarrenBoozer.Vacuum
