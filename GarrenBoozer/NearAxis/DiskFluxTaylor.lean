import GarrenBoozer.NearAxis.DiskPeano
import GarrenBoozer.NearAxis.FluxTaylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Transverse expansions of flux profiles after composition with `q = u²+v²`.
Multiplication by `u` or `v` accounts for the extra order used in Eq. (7). -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Asymptotics Filter Set
open scoped Topology

noncomputable def diskRadiusSquared (p : Transverse) : ℝ := p 0 ^ 2 + p 1 ^ 2

noncomputable def radiusSquaredPolynomial : DiskPolynomial ℝ := X 0 ^ 2 + X 1 ^ 2

private theorem diskRadiusSquared_pos {w : Transverse} (hw : w ≠ 0) : 0 < diskRadiusSquared w := by
  unfold diskRadiusSquared
  by_cases h₀ : w 0 = 0
  · have h₁ : w 1 ≠ 0 := by
      intro h₁
      apply hw
      ext j
      fin_cases j
      · exact h₀
      · exact h₁
    simpa [h₀] using sq_pos_of_ne_zero h₁
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₀) (sq_nonneg _)

private theorem radiusSquaredPolynomial_totalDegree_le : radiusSquaredPolynomial.totalDegree ≤ 2 := by
  have h₀ : IsHomogeneous (X (0 : Fin 2) ^ 2 : DiskPolynomial ℝ) 2 := by
    simpa using (isHomogeneous_X (R := ℝ) (0 : Fin 2)).pow 2
  have h₁ : IsHomogeneous (X (1 : Fin 2) ^ 2 : DiskPolynomial ℝ) 2 := by
    simpa using (isHomogeneous_X (R := ℝ) (1 : Fin 2)).pow 2
  exact (h₀.add h₁).totalDegree_le

private theorem diskRadiusSquared_smul (r : ℝ) (w : Transverse) :
    diskRadiusSquared (r • w) = r ^ 2 * diskRadiusSquared w := by
  simp only [diskRadiusSquared, Pi.smul_apply, smul_eq_mul]
  ring

private theorem radialFlux_tendsto {a : ℝ} (ha : 0 < a) {w : Transverse} (hw : w ≠ 0) :
    Tendsto (fun r : ℝ ↦ r ^ 2 * diskRadiusSquared w) (𝓝[>] (0 : ℝ)) (𝓝[Ioc 0 a] 0) := by
  have hcont : ContinuousAt (fun r : ℝ ↦ r ^ 2 * diskRadiusSquared w) 0 :=
    ((continuous_id.pow 2).mul continuous_const).continuousAt
  have ht₀ : Tendsto (fun r : ℝ ↦ r ^ 2 * diskRadiusSquared w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hcont.continuousWithinAt (s := Ioi 0)).tendsto
  rw [tendsto_nhdsWithin_iff]
  refine ⟨ht₀, ?_⟩
  have hp : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hlt := ht₀.eventually (Iio_mem_nhds ha)
  filter_upwards [hp, hlt] with r hr hlt
  exact ⟨mul_pos (pow_pos hr _) (diskRadiusSquared_pos hw), le_of_lt hlt⟩

theorem DiskPeano.mul_coordinate {f : Transverse → ℝ} {p : DiskPolynomial ℝ} {n : ℕ}
    (h : DiskPeano n f p) (i : Fin 2) : DiskPeano (n + 1) (fun u ↦ f u * u i) (p * X i) := by
  refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
  · simpa using Nat.add_le_add_right h.1 1
  · intro w hw
    have hCoord : (fun r : ℝ ↦ r * w i) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r) :=
      (isBigO_const_mul_self (w i) (fun r : ℝ ↦ r) (𝓝[>] (0 : ℝ))).congr_left (by simp [mul_comm])
    refine ((h.2 w hw).mul_isBigO hCoord).congr (fun r ↦ ?_) (fun r ↦ ?_)
    · simp only [map_mul, eval_X, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [pow_succ]

/-- A linear Peano expansion in flux gives a quadratic transverse expansion,
even if the profile composite has only one classical derivative. -/
theorem diskPeano_of_linear_flux {f : ℝ → ℝ} {a c₀ c₁ : ℝ} (ha : 0 < a)
    (hf : (fun q ↦ f q - c₀ - c₁ * q) =o[𝓝[Ioc 0 a] (0 : ℝ)] (fun q ↦ q)) :
    DiskPeano 2 (fun p ↦ f (diskRadiusSquared p)) (C c₀ + C c₁ * radiusSquaredPolynomial) := by
  refine ⟨(totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
  · simp
  · exact (totalDegree_mul _ _).trans (by simpa using radiusSquaredPolynomial_totalDegree_le)
  intro w hw
  have ht := radialFlux_tendsto ha hw
  have hO : (fun r : ℝ ↦ r ^ 2 * diskRadiusSquared w) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 2) :=
    (isBigO_const_mul_self (diskRadiusSquared w) (fun r : ℝ ↦ r ^ 2) (𝓝[>] (0 : ℝ))).congr_left
      (by simp [mul_comm])
  refine ((hf.comp_tendsto ht).trans_isBigO hO).congr_left (fun r ↦ ?_)
  simp only [Function.comp_apply, map_add, map_mul, eval_C, radiusSquaredPolynomial, map_pow, eval_X,
    diskRadiusSquared_smul]
  simp only [diskRadiusSquared, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cubic contribution `u I(q)/q` or `v I(q)/q` from a `C²` current profile
with `I(0) = 0`. The profile is expressed in units of `q`. -/
theorem diskPeano_currentQuotient_times_coordinate {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ 2 f (Icc 0 a)) (h₀ : f 0 = 0) (i : Fin 2) :
    DiskPeano 3 (fun p ↦ (f (diskRadiusSquared p) / diskRadiusSquared p) * p i)
      ((C (iteratedDerivWithin 1 f (Icc 0 a) 0) +
        C (iteratedDerivWithin 2 f (Icc 0 a) 0 / 2) * radiusSquaredPolynomial) * X i) :=
  (diskPeano_of_linear_flux ha (fluxRatio_littleO ha hf h₀)).mul_coordinate i

/-- The first-order flux-profile expansion applies to `ι−N` on the pressure
branch even when the profile is only `C¹` on the physical interval. -/
theorem diskPeano_firstOrderFluxProfile {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ 1 f (Icc 0 a)) :
    DiskPeano 2 (fun p ↦ f (diskRadiusSquared p))
      (C (f 0) + C (iteratedDerivWithin 1 f (Icc 0 a) 0) * radiusSquaredPolynomial) := by
  apply diskPeano_of_linear_flux ha
  have ht := taylor_isLittleO (n := 1) (convex_Icc (0 : ℝ) a) ⟨le_rfl, ha.le⟩ hf
  refine (ht.mono (nhdsWithin_mono (0 : ℝ) Ioc_subset_Icc_self)).congr (fun q ↦ ?_) (fun q ↦ ?_)
  · simp [smul_eq_mul]
    ring
  · simp

/-- A one-sided C² flux profile gives a quartic transverse Peano expansion
after substituting q. The two finite orders require no extension across
the physical flux endpoint. -/
theorem diskPeano_secondOrderFluxProfile {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ 2 f (Icc 0 a)) :
    DiskPeano 4 (fun p ↦ f (diskRadiusSquared p))
      (C (f 0) + C (iteratedDerivWithin 1 f (Icc 0 a) 0) * radiusSquaredPolynomial +
        C (iteratedDerivWithin 2 f (Icc 0 a) 0 / 2) * radiusSquaredPolynomial^2) := by
  have hq := radiusSquaredPolynomial_totalDegree_le
  have hq₂ : (radiusSquaredPolynomial ^ 2).totalDegree ≤ 4 := by
    rw [pow_two]
    exact (totalDegree_mul _ _).trans (by omega)
  refine ⟨(totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
  · exact (totalDegree_add _ _).trans
      (max_le (by simp) ((totalDegree_mul _ _).trans (by simp; omega)))
  · exact (totalDegree_mul _ _).trans (by simpa using hq₂)
  intro w hw
  have hT := taylor_isLittleO (n := 2) (convex_Icc (0 : ℝ) a) ⟨le_rfl, ha.le⟩ hf
  have ht := radialFlux_tendsto ha hw
  have hT' := (hT.mono (nhdsWithin_mono (0 : ℝ) Ioc_subset_Icc_self)).comp_tendsto ht
  have hO : (fun r : ℝ ↦ (r ^ 2 * diskRadiusSquared w)^2) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 4) :=
    (isBigO_const_mul_self (diskRadiusSquared w ^ 2) (fun r : ℝ ↦ r^4) (𝓝[>] (0 : ℝ))).congr_left
      (by intro r; ring)
  have hO' : ((fun x : ℝ => (x-0)^2) ∘ (fun r : ℝ => r ^ 2 * diskRadiusSquared w))
      =O[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ 4) := hO.congr_left (fun r => by simp)
  refine (hT'.trans_isBigO hO').congr_left (fun r ↦ ?_)
  simp [Function.comp_apply, taylor_within_apply, smul_eq_mul,
    radiusSquaredPolynomial, diskRadiusSquared, Pi.smul_apply]
  ring

/-- The ordinary derivative of a physical flux profile, evaluated off the
axis, has the quadratic transverse expansion supplied by its one-sided
C² data. The proof uses the derivative within the physical interval at
the axis, and never assumes a smooth continuation to negative flux. -/
theorem diskPeano_fluxProfileDerivative {f : ℝ → ℝ} {B₀ a : ℝ}
    (hB₀ : 0 < B₀) (ha : 0 < a) (hf : ContDiffOn ℝ 2 f (Icc 0 (B₀*a/2))) :
    let s := Icc (0 : ℝ) (B₀*a/2)
    let g := fun q => derivWithin f s (B₀*q/2)
    DiskPeano 2 (fun w => deriv f (B₀*diskRadiusSquared w/2))
      (C (g 0) + C (iteratedDerivWithin 1 g (Icc 0 a) 0)*radiusSquaredPolynomial) := by
  intro s g
  let scale := fun q : ℝ => B₀*q/2
  have hscale : ContDiff ℝ 1 scale := by dsimp [scale]; fun_prop
  have hmaps : MapsTo scale (Icc 0 a) s := by
    intro q hq
    exact ⟨div_nonneg (mul_nonneg hB₀.le hq.1) (by norm_num),
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq.2 hB₀.le) (by norm_num)⟩
  have hderiv : ContDiffOn ℝ 1 (derivWithin f s) s :=
    hf.derivWithin (uniqueDiffOn_Icc (by positivity)) (by norm_num)
  have hg : ContDiffOn ℝ 1 g (Icc 0 a) := hderiv.comp hscale.contDiffOn hmaps
  have hp := diskPeano_firstOrderFluxProfile ha hg
  refine ⟨hp.1, fun w hw => ?_⟩
  have hrad := radialFlux_tendsto ha hw
  have hrad₀ := (tendsto_nhdsWithin_iff.mp hrad).1
  have hupper := hrad₀.eventually (Iio_mem_nhds ha)
  have hpos := hrad.eventually (self_mem_nhdsWithin : Ioc 0 a ∈ 𝓝[Ioc 0 a] (0 : ℝ))
  refine (hp.2 w hw).congr' ?_ EventuallyEq.rfl
  filter_upwards [hupper, hpos] with r hur hpr
  have hq : diskRadiusSquared (r • w) ∈ Ioo 0 a := by
    rw [diskRadiusSquared_smul]
    exact ⟨hpr.1, hur⟩
  have hψ : B₀*diskRadiusSquared (r • w)/2 ∈ Ioo 0 (B₀*a/2) :=
    ⟨div_pos (mul_pos hB₀ hq.1) (by norm_num),
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hq.2 hB₀) (by norm_num)⟩
  change derivWithin f s _ - _ = deriv f _ - _
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hψ.1 hψ.2)]

end GarrenBoozer.NearAxis
