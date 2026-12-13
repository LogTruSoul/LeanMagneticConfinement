import GarrenBoozer.Vacuum.FiniteVacuum
import GarrenBoozer.Vacuum.LinearizedLabels
import GarrenBoozer.NearAxis.PeanoResidualRows
import GarrenBoozer.NearAxis.DiskTaylorDerivative

/-! Coefficient extraction for the real meridional coordinates
ξ = R − 1 and z = Z of a normalized vacuum potential. -/

namespace GarrenBoozer.Vacuum

open NearAxis MvPolynomial Filter
open scoped Topology

noncomputable section

def meridionalExponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

def diskCoeff {K : Type*} [CommSemiring K] (p : DiskPolynomial K) (i j : ℕ) : K :=
  p.coeff (meridionalExponent i j)

private theorem meridionalExponent_degree (i j : ℕ) : (meridionalExponent i j).degree = i+j := by
  simp [meridionalExponent]

private theorem meridionalExponent_u (i j : ℕ) :
    meridionalExponent i j + Finsupp.single 0 1 = meridionalExponent (i+1) j := by
  ext l
  fin_cases l <;> simp [meridionalExponent]

private theorem meridionalExponent_v (i j : ℕ) :
    meridionalExponent i j + Finsupp.single 1 1 = meridionalExponent i (j+1) := by
  ext l
  fin_cases l <;> simp [meridionalExponent]

section Polynomial
variable {K : Type} [CommRing K]

private theorem diskCoeff_du (p : DiskPolynomial K) (i j : ℕ) :
    diskCoeff (pderiv 0 p) i j = diskCoeff p (i+1) j * (i+1 : K) := by
  unfold diskCoeff
  rw [coeff_pderiv, meridionalExponent_u]
  simp [meridionalExponent]

private theorem diskCoeff_dv (p : DiskPolynomial K) (i j : ℕ) :
    diskCoeff (pderiv 1 p) i j = diskCoeff p i (j+1) * (j+1 : K) := by
  unfold diskCoeff
  rw [coeff_pderiv, meridionalExponent_v]
  simp [meridionalExponent]

private theorem diskCoeff_uMul_zero (p : DiskPolynomial K) (j : ℕ) :
    diskCoeff (X 0 * p) 0 j = 0 := by
  simp [diskCoeff, coeff_X_mul', meridionalExponent, Finsupp.mem_support_iff]

private theorem diskCoeff_uMul_succ (p : DiskPolynomial K) (i j : ℕ) :
    diskCoeff (X 0 * p) (i+1) j = diskCoeff p i j := by
  unfold diskCoeff
  rw [← meridionalExponent_u, add_comm, coeff_X_mul]

private theorem diskCoeff_add (p q : DiskPolynomial K) (i j : ℕ) :
    diskCoeff (p+q) i j = diskCoeff p i j + diskCoeff q i j := by simp [diskCoeff]

private theorem diskCoeff_sub (p q : DiskPolynomial K) (i j : ℕ) :
    diskCoeff (p-q) i j = diskCoeff p i j - diskCoeff q i j := by simp [diskCoeff]

private theorem diskCoeff_neg (p : DiskPolynomial K) (i j : ℕ) :
    diskCoeff (-p) i j = -diskCoeff p i j := by simp [diskCoeff]

private theorem diskCoeff_CMul (a : K) (p : DiskPolynomial K) (i j : ℕ) :
    diskCoeff (C a * p) i j = a * diskCoeff p i j := by simp [diskCoeff]

/-- The fifteen ordinary coefficients of a disk polynomial through degree four. -/
def diskPotentialJet (p : DiskPolynomial K) : PotentialJet K :=
  ⟨diskCoeff p 0 0, diskCoeff p 1 0, diskCoeff p 0 1,
    diskCoeff p 2 0, diskCoeff p 1 1, diskCoeff p 0 2,
    diskCoeff p 3 0, diskCoeff p 2 1, diskCoeff p 1 2, diskCoeff p 0 3,
    diskCoeff p 4 0, diskCoeff p 3 1, diskCoeff p 2 2, diskCoeff p 1 3, diskCoeff p 0 4⟩

/-- The modal Laplacian multiplied by the square of the physical radius. -/
def diskLaplacian (x : K) (p : DiskPolynomial K) : DiskPolynomial K :=
  let d := pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p)
  d + C 2 * (X 0 * d) + X 0 * (X 0 * d) + pderiv 0 p + X 0 * pderiv 0 p - C x * p

private theorem diskLaplacian_eq (x : K) (p : DiskPolynomial K) :
    diskLaplacian x p = (1+X 0)^2 * (pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p)) +
      (1+X 0)*pderiv 0 p - C x * p := by
  simp only [diskLaplacian, map_ofNat]
  ring

end Polynomial

theorem diskPotentialJet_harmonic {K : Type} [Field K] [CharZero K]
    (x : K) (p : DiskPolynomial K) (hp : JetEq 2 (diskLaplacian x p) 0) :
    (diskPotentialJet p).Harmonic x := by
  have h (i j : ℕ) (hn : i+j ≤ 2) : diskCoeff (diskLaplacian x p) i j = 0 := by
    exact (hp (meridionalExponent i j) (by rwa [meridionalExponent_degree])).trans (by simp)
  constructor
  case' c00 => have e := h 0 0 (by decide)
  case' c10 => have e := h 1 0 (by decide)
  case' c01 => have e := h 0 1 (by decide)
  case' c20 => have e := h 2 0 (by decide)
  case' c11 => have e := h 1 1 (by decide)
  case' c02 => have e := h 0 2 (by decide)
  all_goals
    norm_num only [diskLaplacian, diskCoeff_add, diskCoeff_sub, diskCoeff_CMul,
      diskCoeff_uMul_zero, diskCoeff_uMul_succ, diskCoeff_du, diskCoeff_dv] at e
    dsimp only [diskPotentialJet]
    linear_combination e

/-- Physical radial coordinate of a point written in centered disk coordinates. -/
def meridionalRadius (w : Transverse) : ℝ := 1 + w 0

/-- The scalar modal equation of the normalized potential, with the radial
denominators cleared. It is imposed on a neighborhood of ξ = z = 0. -/
def modalLaplacian (x : ℝ) (U : Transverse → ℝ) (w : Transverse) : ℝ :=
  (meridionalRadius w)^2 * (transversePartial (transversePartial U 0) 0 w +
    transversePartial (transversePartial U 1) 1 w) +
    meridionalRadius w * transversePartial U 0 w - x * U w

private theorem peano_of_smooth {n : ℕ} {U : Transverse → ℝ}
    (hU : ContDiffAt ℝ (n : WithTop ℕ∞) U 0) : PeanoJet n U (diskTaylor U n) :=
  (diskPeano_diskTaylor hU).toPeanoJet

private theorem meridionalRadius_peano (n : ℕ) :
    PeanoJet n meridionalRadius (1+X 0) := by
  have he : (fun w => eval w (1+X 0)) = meridionalRadius := by
    funext w
    simp [meridionalRadius]
  rw [← he]
  exact PeanoJet.poly n (1+X 0)

private theorem transversePartial_smooth {n : WithTop ℕ∞} {U : Transverse → ℝ}
    (hU : ContDiffAt ℝ (n+1) U 0) (i : Fin 2) : ContDiffAt ℝ n (transversePartial U i) 0 :=
  (hU.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem transversePartial_peano {n : ℕ} {U : Transverse → ℝ}
    (hU : ContDiffAt ℝ ((n : WithTop ℕ∞)+1) U 0) (i : Fin 2) :
    PeanoJet n (transversePartial U i) (pderiv i (diskTaylor U (n+1))) := by
  rw [← diskTaylor_transversePartial hU i]
  exact peano_of_smooth (transversePartial_smooth hU i)

private theorem modalLaplacian_peano (x : ℝ) {U : Transverse → ℝ}
    (hU : ContDiffAt ℝ 4 U 0) :
    PeanoJet 2 (modalLaplacian x U) (diskLaplacian x (diskTaylor U 4)) := by
  let p := diskTaylor U 4
  have h1 (i : Fin 2) := transversePartial_peano (n := 3) (by exact hU) i
  have h2 (i : Fin 2) :
      PeanoJet 2 (transversePartial (transversePartial U i) i) (pderiv i (pderiv i p)) := by
    have hUi : ContDiffAt ℝ 3 (transversePartial U i) 0 := transversePartial_smooth hU i
    rw [← diskTaylor_transversePartial (n := 3) (by exact hU) i]
    exact transversePartial_peano hUi i
  have hR := meridionalRadius_peano 2
  have hD : PeanoJet 2 (transversePartial U 0) (pderiv 0 p) := (h1 0).weaken (by decide)
  have hU2 : PeanoJet 2 U p := (peano_of_smooth (n := 4) hU).weaken (by decide)
  have hx := PeanoJet.const 2 x
  rw [diskLaplacian_eq]
  unfold modalLaplacian
  simp_rw [pow_two]
  exact (((hR.mul hR).mul ((h2 0).add (h2 1))).add (hR.mul hD)).sub (hx.mul hU2)

/-- An actual local meridional solution contributes all six harmonic Taylor
rows. Spatial C⁴ suffices for the order-two equation. -/
theorem harmonic_of_modalLaplacian (x : ℝ) {U : Transverse → ℝ}
    (hU : ContDiffAt ℝ 4 U 0)
    (hPDE : modalLaplacian x U =ᶠ[𝓝 0] 0) :
    (diskPotentialJet (diskTaylor U 4)).Harmonic x := by
  apply diskPotentialJet_harmonic
  apply (modalLaplacian_peano x hU).eq_zero_of_rays
  intro w _
  have hLine : ContinuousAt (fun r : ℝ => r • w) 0 :=
    (continuous_id.smul continuous_const).continuousAt
  have ht : Tendsto (fun r : ℝ => r • w) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Transverse)) := by
    simpa only [zero_smul] using (hLine.continuousWithinAt (s := Set.Ioi 0)).tendsto
  exact hPDE.comp_tendsto ht

/-- The normalized fixed-label strength variation of a local meridional potential. -/
def modalStrength (x : ℝ) (U : Transverse → ℝ) (w : Transverse) : ℝ :=
  -transversePartial U 0 w - x * (U w / meridionalRadius w)

private def radialInv3 {K : Type} [CommRing K] : DiskPolynomial K :=
  1 - X 0 + X 0 * (X 0 - X 0 * X 0)

private theorem radialInv3_mul_radius : JetEq 3 ((radialInv3 : DiskPolynomial ℝ) * (1+X 0)) 1 := by
  have he : (radialInv3 : DiskPolynomial ℝ) * (1+X 0) = 1 - (X 0)^4 := by
    unfold radialInv3
    ring
  rw [he]
  intro d hd
  have hz := (isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) 4).coeff_eq_zero
    (show d.degree ≠ 4 by omega)
  rw [coeff_sub, hz, sub_zero]

/-- Cubic polynomial for the strength variation after substituting
the truncated inverse radius. -/
def diskStrengthPolynomial {K : Type} [CommRing K] (x : K) (p : DiskPolynomial K) :
    DiskPolynomial K :=
  -pderiv 0 p - C x * (radialInv3 * p)

private theorem modalStrength_smooth (x : ℝ) {U : Transverse → ℝ}
    (hU : ContDiffAt ℝ 4 U 0) : ContDiffAt ℝ 3 (modalStrength x U) 0 := by
  have hr : ContDiffAt ℝ 3 meridionalRadius 0 := by
    unfold meridionalRadius
    fun_prop
  have hne : meridionalRadius 0 ≠ 0 := by simp [meridionalRadius]
  have hu : ContDiffAt ℝ 3 U 0 := hU.of_le (by norm_num)
  have hd : ContDiffAt ℝ 3 (transversePartial U 0) 0 := transversePartial_smooth hU 0
  exact hd.neg.sub (contDiffAt_const.mul (hu.div hr hne))

private theorem modalStrength_peano (x : ℝ) {U : Transverse → ℝ}
    (hU : ContDiffAt ℝ 4 U 0) :
    PeanoJet 3 (modalStrength x U) (diskStrengthPolynomial x (diskTaylor U 4)) := by
  let p := diskTaylor U 4
  have hc : ContinuousAt meridionalRadius 0 := by
    unfold meridionalRadius
    exact (continuous_const.add (continuous_apply 0)).continuousAt
  have hR := meridionalRadius_peano 3
  have hU3 : PeanoJet 3 U p := (peano_of_smooth (n := 4) hU).weaken (by decide)
  have hprod : JetEq 3 ((radialInv3*p)*(1+X 0)) p := by
    have he : (radialInv3*p)*(1+X 0) = (radialInv3*(1+X 0))*p := by ring
    have h := radialInv3_mul_radius.mul (show JetEq 3 p p from fun _ _ => rfl)
    rwa [one_mul, ← he] at h
  have hquo := hU3.div hR hc (by simp [meridionalRadius]) hprod
  have hD := transversePartial_peano (n := 3) (by exact hU) (0 : Fin 2)
  have hz := PeanoJet.const 3 (0 : ℝ)
  have hneg : PeanoJet 3 (-(transversePartial U 0)) (-pderiv 0 p) := by
    change PeanoJet 3 (0 : Transverse → ℝ) (C 0) at hz
    simpa only [map_zero, zero_sub] using hz.sub hD
  exact hneg.sub ((PeanoJet.const 3 x).mul hquo)

/-- For an actual meridional potential, the apparent radial division preserves
the stated finite Taylor prediction. -/
theorem modalStrength_taylor (x : ℝ) {U : Transverse → ℝ}
    (hU : ContDiffAt ℝ 4 U 0) :
    diskTaylor (modalStrength x U) 3 = truncate 3 (diskStrengthPolynomial x (diskTaylor U 4)) :=
  (diskPeano_diskTaylor (modalStrength_smooth x hU)).unique (modalStrength_peano x hU)

/-- The seven quadratic and cubic coefficients used in the norm bound
are the ordinary monomial coefficients of a disk strength polynomial. -/
def diskStrengthJet {K : Type} [CommRing K] (p : DiskPolynomial K) : Jets K :=
  ⟨diskCoeff p 2 0, diskCoeff p 1 1, diskCoeff p 0 2, diskCoeff p 3 0,
    diskCoeff p 2 1, diskCoeff p 1 2, diskCoeff p 0 3⟩

private theorem diskStrengthPolynomial_explicit {K : Type} [CommRing K] (x : K)
    (p : DiskPolynomial K) :
    diskStrengthPolynomial x p =
      -pderiv 0 p - C x * (p-X 0*p + X 0*(X 0*p) - X 0*(X 0*(X 0*p))) := by
  unfold diskStrengthPolynomial radialInv3
  ring

private theorem diskStrengthJet_correct {K : Type} [Field K] [CharZero K] (x : K)
    (p : DiskPolynomial K) :
    diskStrengthJet (diskStrengthPolynomial x p) = (diskPotentialJet p).strength x := by
  rw [diskStrengthPolynomial_explicit]
  unfold diskStrengthJet PotentialJet.strength diskPotentialJet
  congr 1 <;> norm_num only [diskCoeff_add, diskCoeff_sub, diskCoeff_neg, diskCoeff_CMul,
    diskCoeff_uMul_zero, diskCoeff_uMul_succ, diskCoeff_du] <;> ring

private theorem diskCoeff_truncate {K : Type} [CommRing K]
    (n : ℕ) (p : DiskPolynomial K) (i j : ℕ) (hn : i+j ≤ n) :
    diskCoeff (truncate n p) i j = diskCoeff p i j :=
  truncate_jetEq n p (meridionalExponent i j) (by rwa [meridionalExponent_degree])

private theorem diskStrengthJet_truncate {K : Type} [CommRing K] (p : DiskPolynomial K) :
    diskStrengthJet (truncate 3 p) = diskStrengthJet p := by
  unfold diskStrengthJet
  congr 1 <;> apply diskCoeff_truncate <;> decide

/-- The strength data in the vacuum norm estimate agree with the actual
quadratic and cubic coefficients of the fixed-label variation. -/
theorem modalStrength_jet (x : ℝ) {U : Transverse → ℝ}
    (hU : ContDiffAt ℝ 4 U 0) :
    diskStrengthJet (diskTaylor (modalStrength x U) 3) =
      (diskPotentialJet (diskTaylor U 4)).strength x := by
  rw [modalStrength_taylor x hU, diskStrengthJet_truncate, diskStrengthJet_correct]

/-- Vanishing constant and linear strength Taylor coefficients supply the
three lower-order hypotheses in the normalized potential-jet bounds. -/
private theorem lowerZero_of_diskStrength {K : Type} [Field K] [CharZero K] (x : K)
    (p : DiskPolynomial K)
    (h0 : diskCoeff (diskStrengthPolynomial x p) 0 0 = 0)
    (h1 : diskCoeff (diskStrengthPolynomial x p) 1 0 = 0)
    (h2 : diskCoeff (diskStrengthPolynomial x p) 0 1 = 0) :
    (diskPotentialJet p).LowerZero x := by
  rw [diskStrengthPolynomial_explicit] at h0 h1 h2
  norm_num only [diskCoeff_add, diskCoeff_sub, diskCoeff_neg, diskCoeff_CMul,
    diskCoeff_uMul_zero, diskCoeff_uMul_succ, diskCoeff_du] at h0 h1 h2
  constructor <;> dsimp [diskPotentialJet]
  · linear_combination -h0
  · linear_combination -h0 - h1
  · linear_combination -h2

theorem lowerZero_of_modalStrength (x : ℝ) {U : Transverse → ℝ}
    (hU : ContDiffAt ℝ 4 U 0)
    (h0 : diskCoeff (diskTaylor (modalStrength x U) 3) 0 0 = 0)
    (h1 : diskCoeff (diskTaylor (modalStrength x U) 3) 1 0 = 0)
    (h2 : diskCoeff (diskTaylor (modalStrength x U) 3) 0 1 = 0) :
    (diskPotentialJet (diskTaylor U 4)).LowerZero x := by
  rw [modalStrength_taylor x hU, diskCoeff_truncate _ _ _ _ (by decide)] at h0 h1 h2
  exact lowerZero_of_diskStrength x _ h0 h1 h2

private theorem transversePartial_taylorConstant {U : Transverse → ℝ}
    (hU : ContDiffAt ℝ 4 U 0) (i : Fin 2) :
    diskCoeff (pderiv i (diskTaylor U 4)) 0 0 = transversePartial U i 0 := by
  have hp := (transversePartial_peano (n := 3) (by exact hU) i).weaken (n := 0) (by decide)
  have hs : ContDiffAt ℝ 3 (transversePartial U i) 0 := transversePartial_smooth hU i
  have h0 : ContDiffAt ℝ 0 (transversePartial U i) 0 := hs.of_le (by norm_num)
  have h := (diskPeano_diskTaylor (n := 0) h0).unique hp
  have e := congrArg (fun p => diskCoeff p 0 0) h
  rw [diskCoeff_truncate _ _ _ _ (by decide)] at e
  simpa [diskTaylor, multilinearDiagonalPolynomial, diskCoeff, meridionalExponent] using e.symm

theorem diskPotentialJet_firstPartials {U : Transverse → ℝ} (hU : ContDiffAt ℝ 4 U 0) :
    (diskPotentialJet (diskTaylor U 4)).u10 = transversePartial U 0 0 ∧
      (diskPotentialJet (diskTaylor U 4)).u01 = transversePartial U 1 0 := by
  have he0 := transversePartial_taylorConstant hU 0
  have he1 := transversePartial_taylorConstant hU 1
  norm_num [diskCoeff_du] at he0
  norm_num [diskCoeff_dv] at he1
  exact ⟨he0, he1⟩

/-- Actual complex directional partial derivatives, in real disk variables. -/
def meridionalPartial (U : Transverse → ℂ) (i : Fin 2) (w : Transverse) : ℂ :=
  fderiv ℝ U w (transverseBasis i)

/-- The complex modal equation in its denominator-cleared form. -/
def complexModalLaplacian (x : ℝ) (U : Transverse → ℂ) (w : Transverse) : ℂ :=
  (meridionalRadius w)^2 • (meridionalPartial (meridionalPartial U 0) 0 w +
    meridionalPartial (meridionalPartial U 1) 1 w) +
    meridionalRadius w • meridionalPartial U 0 w - x • U w

/-- The normalized complex strength variation in the fixed magnetic labels. -/
def complexModalStrength (x : ℝ) (U : Transverse → ℂ) (w : Transverse) : ℂ :=
  -meridionalPartial U 0 w - x • ((meridionalRadius w)⁻¹ • U w)

private theorem eventually_smooth_nat {U : Transverse → ℂ} {w : Transverse} {n : ℕ}
    (hU : ContDiffAt ℝ (n : WithTop ℕ∞) U w) :
    ∀ᶠ a in 𝓝 w, ContDiffAt ℝ (n : WithTop ℕ∞) U a := by
  apply hU.eventually
  change (((n : ℕ∞) : WithTop ℕ∞)) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact fun h => ENat.natCast_ne_top n (WithTop.coe_injective h)

private theorem transversePartial_project (P : ℂ →L[ℝ] ℝ) {U : Transverse → ℂ} {w : Transverse}
    (hU : DifferentiableAt ℝ U w) (i : Fin 2) :
    transversePartial (P ∘ U) i w = P (meridionalPartial U i w) := by
  unfold transversePartial meridionalPartial
  rw [P.fderiv_comp_left hU]
  rfl

private theorem transversePartial_projectTwice (P : ℂ →L[ℝ] ℝ) {U : Transverse → ℂ} {w : Transverse}
    (hU : ContDiffAt ℝ 2 U w) (i : Fin 2) :
    transversePartial (transversePartial (P ∘ U) i) i w =
      P (meridionalPartial (meridionalPartial U i) i w) := by
  have hUi : ContDiffAt ℝ 1 (meridionalPartial U i) w :=
    (hU.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const
  have hEq : transversePartial (P ∘ U) i =ᶠ[𝓝 w] P ∘ meridionalPartial U i := by
    filter_upwards [eventually_smooth_nat (n := 2) hU] with a ha
    exact transversePartial_project P (ha.differentiableAt (by norm_num)) i
  change fderiv ℝ (transversePartial (P ∘ U) i) w (transverseBasis i) = _
  rw [hEq.fderiv_eq]
  exact transversePartial_project P (hUi.differentiableAt (by norm_num)) i

private theorem modalLaplacian_project (P : ℂ →L[ℝ] ℝ) (x : ℝ)
    {U : Transverse → ℂ} {w : Transverse} (hU : ContDiffAt ℝ 2 U w) :
    modalLaplacian x (P ∘ U) w = P (complexModalLaplacian x U w) := by
  unfold modalLaplacian complexModalLaplacian
  rw [transversePartial_projectTwice P hU, transversePartial_projectTwice P hU,
    transversePartial_project P (hU.differentiableAt (by norm_num))]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, Function.comp_apply]

private theorem modalStrength_project (P : ℂ →L[ℝ] ℝ) (x : ℝ)
    {U : Transverse → ℂ} {w : Transverse} (hU : DifferentiableAt ℝ U w) :
    modalStrength x (P ∘ U) w = P (complexModalStrength x U w) := by
  unfold modalStrength complexModalStrength
  rw [transversePartial_project P hU]
  simp only [map_sub, map_neg, map_smul, smul_eq_mul, Function.comp_apply, div_eq_inv_mul]

private theorem modalLaplacian_project_near (P : ℂ →L[ℝ] ℝ) (x : ℝ) {U : Transverse → ℂ}
    (hU : ContDiffAt ℝ 4 U 0) (hp : complexModalLaplacian x U =ᶠ[𝓝 0] 0) :
    modalLaplacian x (P ∘ U) =ᶠ[𝓝 0] 0 := by
  filter_upwards [eventually_smooth_nat (n := 4) hU, hp] with w hw hpw
  rw [modalLaplacian_project P x (hw.of_le (by norm_num)), hpw]
  exact P.map_zero

private theorem modalStrength_project_near (P : ℂ →L[ℝ] ℝ) (x : ℝ) {U : Transverse → ℂ}
    (hU : ContDiffAt ℝ 4 U 0) :
    modalStrength x (P ∘ U) =ᶠ[𝓝 0] P ∘ complexModalStrength x U := by
  filter_upwards [eventually_smooth_nat (n := 4) hU] with w hw
  exact modalStrength_project P x (hw.differentiableAt (by norm_num))

private def combineComponents (p q : DiskPolynomial ℝ) : DiskPolynomial ℂ :=
  map Complex.ofRealHom p + C Complex.I * map Complex.ofRealHom q

/-- The finite Taylor polynomial of a complex mode in real disk variables. -/
def complexDiskTaylor (U : Transverse → ℂ) (n : ℕ) : DiskPolynomial ℂ :=
  combineComponents (diskTaylor (Complex.reCLM ∘ U) n) (diskTaylor (Complex.imCLM ∘ U) n)

private theorem combineComponents_coeff (p q : DiskPolynomial ℝ) (d : Fin 2 →₀ ℕ) :
    (combineComponents p q).coeff d = (p.coeff d : ℂ) + Complex.I * (q.coeff d : ℂ) := by
  simp [combineComponents, coeff_C_mul, coeff_map]

private theorem combineComponents_truncate (n : ℕ) (p q : DiskPolynomial ℝ) :
    combineComponents (truncate n p) (truncate n q) = truncate n (combineComponents p q) := by
  ext d
  by_cases hd : d.degree ≤ n <;> simp [combineComponents_coeff, coeff_truncate, hd]

private theorem combineComponents_laplacian (x : ℝ) (p q : DiskPolynomial ℝ) :
    diskLaplacian (x : ℂ) (combineComponents p q) =
      combineComponents (diskLaplacian x p) (diskLaplacian x q) := by
  have hx : Complex.ofRealHom x = (x : ℂ) := rfl
  simp only [combineComponents, diskLaplacian, map_add, map_sub, map_mul, map_C, map_X,
    pderiv_map, pderiv_C_mul, map_ofNat, hx]
  ring

private theorem combineComponents_strength (x : ℝ) (p q : DiskPolynomial ℝ) :
    diskStrengthPolynomial (x : ℂ) (combineComponents p q) =
      combineComponents (diskStrengthPolynomial x p) (diskStrengthPolynomial x q) := by
  have hx : Complex.ofRealHom x = (x : ℂ) := rfl
  simp only [combineComponents, diskStrengthPolynomial, radialInv3, map_add, map_sub, map_mul,
    map_C, map_X, map_one, map_neg, pderiv_map, pderiv_C_mul, hx]
  ring

private theorem diskTaylor_congr {f g : Transverse → ℝ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    diskTaylor f n = diskTaylor g n := by
  unfold diskTaylor
  apply Finset.sum_congr rfl
  intro k _
  rw [(h.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]

private theorem projection_smooth (P : ℂ →L[ℝ] ℝ)
    {U : Transverse → ℂ} (hU : ContDiffAt ℝ 4 U 0) : ContDiffAt ℝ 4 (P ∘ U) 0 :=
  P.contDiff.contDiffAt.comp 0 hU

/-- The complex Fourier amplitude satisfies the actual degree-four potential
constraints when its meridional PDE holds locally. -/
theorem harmonic_of_complexModalLaplacian (x : ℝ) {U : Transverse → ℂ}
    (hU : ContDiffAt ℝ 4 U 0)
    (hp : complexModalLaplacian x U =ᶠ[𝓝 0] 0) :
    (diskPotentialJet (complexDiskTaylor U 4)).Harmonic (x : ℂ) := by
  apply diskPotentialJet_harmonic
  have hproj (P : ℂ →L[ℝ] ℝ) : JetEq 2 (diskLaplacian x (diskTaylor (P ∘ U) 4)) 0 := by
    apply (modalLaplacian_peano x (projection_smooth P hU)).eq_zero_of_rays
    intro w _
    have hLine : ContinuousAt (fun r : ℝ => r • w) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have ht : Tendsto (fun r : ℝ => r • w) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Transverse)) := by
      simpa only [zero_smul] using (hLine.continuousWithinAt (s := Set.Ioi 0)).tendsto
    exact (modalLaplacian_project_near P x hU hp).comp_tendsto ht
  unfold complexDiskTaylor
  rw [combineComponents_laplacian]
  intro d hd
  simp [combineComponents_coeff, hproj Complex.reCLM d hd, hproj Complex.imCLM d hd]

/-- The actual complex strength Taylor polynomial through cubic order. -/
theorem complexModalStrength_taylor (x : ℝ) {U : Transverse → ℂ}
    (hU : ContDiffAt ℝ 4 U 0) :
    complexDiskTaylor (complexModalStrength x U) 3 =
      truncate 3 (diskStrengthPolynomial (x : ℂ) (complexDiskTaylor U 4)) := by
  have hproj (P : ℂ →L[ℝ] ℝ) :
      diskTaylor (P ∘ complexModalStrength x U) 3 =
        truncate 3 (diskStrengthPolynomial x (diskTaylor (P ∘ U) 4)) := by
    rw [← diskTaylor_congr (modalStrength_project_near P x hU)]
    exact modalStrength_taylor x (projection_smooth P hU)
  unfold complexDiskTaylor
  rw [hproj Complex.reCLM, hproj Complex.imCLM, combineComponents_truncate,
    combineComponents_strength]

theorem complexModalStrength_jet (x : ℝ) {U : Transverse → ℂ}
    (hU : ContDiffAt ℝ 4 U 0) :
    diskStrengthJet (complexDiskTaylor (complexModalStrength x U) 3) =
      (diskPotentialJet (complexDiskTaylor U 4)).strength (x : ℂ) := by
  rw [complexModalStrength_taylor x hU, diskStrengthJet_truncate, diskStrengthJet_correct]

theorem lowerZero_of_complexModalStrength (x : ℝ) {U : Transverse → ℂ}
    (hU : ContDiffAt ℝ 4 U 0)
    (h0 : diskCoeff (complexDiskTaylor (complexModalStrength x U) 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor (complexModalStrength x U) 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor (complexModalStrength x U) 3) 0 1 = 0) :
    (diskPotentialJet (complexDiskTaylor U 4)).LowerZero (x : ℂ) := by
  rw [complexModalStrength_taylor x hU, diskCoeff_truncate _ _ _ _ (by decide)] at h0 h1 h2
  exact lowerZero_of_diskStrength (x : ℂ) _ h0 h1 h2

theorem complexPotentialJet_firstPartials {U : Transverse → ℂ} (hU : ContDiffAt ℝ 4 U 0) :
    (diskPotentialJet (complexDiskTaylor U 4)).u10 = meridionalPartial U 0 0 ∧
      (diskPotentialJet (complexDiskTaylor U 4)).u01 = meridionalPartial U 1 0 := by
  have hR := diskPotentialJet_firstPartials (projection_smooth Complex.reCLM hU)
  have hI := diskPotentialJet_firstPartials (projection_smooth Complex.imCLM hU)
  dsimp only [diskPotentialJet] at hR hI
  constructor <;> apply Complex.ext <;>
    simp only [diskPotentialJet, complexDiskTaylor, diskCoeff, combineComponents_coeff,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      sub_zero, zero_add, add_zero]
  · exact hR.1.trans (transversePartial_project Complex.reCLM (hU.differentiableAt (by norm_num)) 0)
  · exact hI.1.trans (transversePartial_project Complex.imCLM (hU.differentiableAt (by norm_num)) 0)
  · exact hR.2.trans (transversePartial_project Complex.reCLM (hU.differentiableAt (by norm_num)) 1)
  · exact hI.2.trans (transversePartial_project Complex.imCLM (hU.differentiableAt (by norm_num)) 1)

/-- The sharp norm inequalities for a local complex meridional solution of
the actual normalized PDE. These are its genuine strength Taylor coefficients. -/
theorem vacuum_bounds_of_complexMode (x : ℝ) (hx : 4 ≤ x) {U : Transverse → ℂ}
    (hU : ContDiffAt ℝ 4 U 0)
    (hp : complexModalLaplacian x U =ᶠ[𝓝 0] 0)
    (h0 : diskCoeff (complexDiskTaylor (complexModalStrength x U) 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor (complexModalStrength x U) 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor (complexModalStrength x U) 3) 0 1 = 0) :
    let F := meridionalPartial U 0 0
    let G := meridionalPartial U 1 0
    let g := diskStrengthJet (complexDiskTaylor (complexModalStrength x U) 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖G‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x F G ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) := by
  have h := vacuum_jet_bounds x hx (diskPotentialJet (complexDiskTaylor U 4))
    (harmonic_of_complexModalLaplacian x hU hp) (lowerZero_of_complexModalStrength x hU h0 h1 h2)
  rcases complexPotentialJet_firstPartials hU with ⟨hF, hG⟩
  dsimp only at h ⊢
  rw [hF, hG, ← complexModalStrength_jet x hU] at h
  exact h

/-- When the fixed-label variation has zero Taylor coefficients through
cubic order, the two actual modal displacements vanish. -/
theorem vacuum_rigidity_of_complexMode (x : ℝ) (hx : 4 ≤ x) {U : Transverse → ℂ}
    (hU : ContDiffAt ℝ 4 U 0)
    (hp : complexModalLaplacian x U =ᶠ[𝓝 0] 0)
    (h0 : diskCoeff (complexDiskTaylor (complexModalStrength x U) 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor (complexModalStrength x U) 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor (complexModalStrength x U) 3) 0 1 = 0)
    (hg : diskStrengthJet (complexDiskTaylor (complexModalStrength x U) 3) = ⟨0,0,0,0,0,0,0⟩) :
    meridionalPartial U 0 0 = 0 ∧ meridionalPartial U 1 0 = 0 := by
  have h := vacuum_jet_rigidity x hx (diskPotentialJet (complexDiskTaylor U 4))
    (harmonic_of_complexModalLaplacian x hU hp) (lowerZero_of_complexModalStrength x hU h0 h1 h2)
    ((complexModalStrength_jet x hU).symm.trans hg)
  rcases complexPotentialJet_firstPartials hU with ⟨hF, hG⟩
  rwa [hF, hG] at h

/-- The meridional PDE in equation (vacuum-mode), before clearing the radius. -/
def complexModalEquation (x : ℝ) (V : Transverse → ℂ) (w : Transverse) : ℂ :=
  meridionalPartial (meridionalPartial V 0) 0 w + meridionalPartial V 0 w / (meridionalRadius w : ℂ) +
    meridionalPartial (meridionalPartial V 1) 1 w - (x : ℂ) * V w / (meridionalRadius w : ℂ)^2

private theorem complexModalLaplacian_clear_radius (x : ℝ) (V : Transverse → ℂ) (w : Transverse)
    (hR : meridionalRadius w ≠ 0) :
    complexModalLaplacian x V w =
      (meridionalRadius w : ℂ)^2 * complexModalEquation x V w := by
  have hRc := Complex.ofReal_ne_zero.mpr hR
  simp only [complexModalLaplacian, complexModalEquation, Complex.real_smul, Complex.ofReal_pow]
  field_simp
  ring

private theorem eventually_radius_ne_zero : ∀ᶠ w : Transverse in 𝓝 0, meridionalRadius w ≠ 0 := by
  have hR : ContinuousAt meridionalRadius 0 :=
    (continuous_const.add (continuous_apply 0)).continuousAt
  exact hR.eventually_ne (by simp [meridionalRadius])

private theorem meridionalPartial_div {V : Transverse → ℂ} (d : ℂ) {w : Transverse}
    (hV : DifferentiableAt ℝ V w) (i : Fin 2) :
    meridionalPartial (fun w => V w / d) i w = meridionalPartial V i w / d := by
  unfold meridionalPartial
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const hV]
  simp [smul_eq_mul, mul_comm]

private theorem meridionalPartial_div_twice {V : Transverse → ℂ} (d : ℂ) {w : Transverse}
    (hV : ContDiffAt ℝ 2 V w) (i : Fin 2) :
    meridionalPartial (meridionalPartial (fun w => V w / d) i) i w =
      meridionalPartial (meridionalPartial V i) i w / d := by
  have hVi : ContDiffAt ℝ 1 (meridionalPartial V i) w :=
    (hV.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const
  have hEq : meridionalPartial (fun w => V w / d) i =ᶠ[𝓝 w]
      fun a => meridionalPartial V i a / d := by
    filter_upwards [eventually_smooth_nat (n := 2) hV] with a ha
    exact meridionalPartial_div d (ha.differentiableAt (by norm_num)) i
  change fderiv ℝ (meridionalPartial (fun w => V w / d) i) w (transverseBasis i) = _
  rw [hEq.fderiv_eq]
  exact meridionalPartial_div d (hVi.differentiableAt (by norm_num)) i

/-- Normalizing a local mode by division by d preserves the modal equation.
The normalization uses only a neighborhood where the physical radius is nonzero. -/
theorem normalized_complexModalLaplacian (d : ℂ) (x : ℝ) {V : Transverse → ℂ}
    (hV : ContDiffAt ℝ 2 V 0) (hp : complexModalEquation x V =ᶠ[𝓝 0] 0) :
    complexModalLaplacian x (fun w => V w / d) =ᶠ[𝓝 0] 0 := by
  filter_upwards [eventually_smooth_nat (n := 2) hV, hp, eventually_radius_ne_zero] with w hw hpw hR
  have hVw := hw.differentiableAt (by norm_num)
  change complexModalLaplacian x (fun a => V a / d) w = 0
  calc
    _ = complexModalLaplacian x V w / d := by
      unfold complexModalLaplacian
      rw [meridionalPartial_div_twice d hw, meridionalPartial_div_twice d hw,
        meridionalPartial_div d hVw]
      simp only [Complex.real_smul, div_eq_mul_inv]
      ring
    _ = 0 := by rw [complexModalLaplacian_clear_radius x V w hR, show complexModalEquation x V w = 0 from hpw,
        mul_zero, zero_div]

/-- The unnormalized mode strength in equation (vacuum-mode). -/
def unnormalizedModalStrength (d : ℂ) (x : ℝ) (V : Transverse → ℂ) (w : Transverse) : ℂ :=
  -((meridionalRadius w : ℂ) * meridionalPartial V 0 w + (x : ℂ) * V w) /
    (d * (meridionalRadius w : ℂ))

theorem normalized_complexModalStrength (d : ℂ) (x : ℝ) {V : Transverse → ℂ}
    (hd : d ≠ 0) (hV : ContDiffAt ℝ 1 V 0) :
    complexModalStrength x (fun w => V w / d) =ᶠ[𝓝 0] unnormalizedModalStrength d x V := by
  filter_upwards [eventually_smooth_nat (n := 1) hV, eventually_radius_ne_zero] with w hw hR
  have hRc := Complex.ofReal_ne_zero.mpr hR
  change complexModalStrength x (fun a => V a / d) w = unnormalizedModalStrength d x V w
  unfold complexModalStrength unnormalizedModalStrength
  simp only [meridionalPartial_div d (hw.differentiableAt (by norm_num)), Complex.real_smul,
    Complex.ofReal_inv]
  field_simp
  ring

theorem complexDiskTaylor_congr {f g : Transverse → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    complexDiskTaylor f n = complexDiskTaylor g n := by
  unfold complexDiskTaylor
  rw [diskTaylor_congr (h.fun_comp Complex.reCLM), diskTaylor_congr (h.fun_comp Complex.imCLM)]

set_option maxHeartbeats 500000 in
/-- The vacuum estimates in terms of the original potential V of equation
(vacuum-mode), its meridional derivatives divided by d, and the actual
strength variation of that equation. -/
theorem vacuum_bounds_of_modalPotential (d : ℂ) (x : ℝ) (hd : d ≠ 0) (hx : 4 ≤ x)
    {V : Transverse → ℂ} (hV : ContDiffAt ℝ 4 V 0)
    (hp : complexModalEquation x V =ᶠ[𝓝 0] 0)
    (h0 : diskCoeff (complexDiskTaylor (unnormalizedModalStrength d x V) 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor (unnormalizedModalStrength d x V) 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor (unnormalizedModalStrength d x V) 3) 0 1 = 0) :
    let F := meridionalPartial V 0 0 / d
    let G := meridionalPartial V 1 0 / d
    let g := diskStrengthJet (complexDiskTaylor (unnormalizedModalStrength d x V) 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖G‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x F G ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) := by
  let U := fun w => V w / d
  have hU : ContDiffAt ℝ 4 U 0 := hV.div_const d
  have hUV : complexDiskTaylor (complexModalStrength x U) 3 =
      complexDiskTaylor (unnormalizedModalStrength d x V) 3 := complexDiskTaylor_congr
    (normalized_complexModalStrength d x hd (hV.of_le (by norm_num))) 3
  have hPDE : complexModalLaplacian x U =ᶠ[𝓝 0] 0 :=
    normalized_complexModalLaplacian d x (hV.of_le (by norm_num)) hp
  have h := vacuum_bounds_of_complexMode x hx (U := U) hU hPDE
    ((congrArg (fun p => diskCoeff p 0 0) hUV).trans h0)
    ((congrArg (fun p => diskCoeff p 1 0) hUV).trans h1)
    ((congrArg (fun p => diskCoeff p 0 1) hUV).trans h2)
  dsimp only at h ⊢
  have hF : meridionalPartial U 0 0 = meridionalPartial V 0 0 / d :=
    meridionalPartial_div d (hV.differentiableAt (by norm_num)) 0
  have hG : meridionalPartial U 1 0 = meridionalPartial V 1 0 / d :=
    meridionalPartial_div d (hV.differentiableAt (by norm_num)) 1
  simpa only [hF, hG, hUV] using h

/-- The all-mode joint RMS bound in squared units for the original mode
potential. In the physical application x = m², with |m| ≥ 2. -/
theorem vacuum_allModes_bound_of_modalPotential (d : ℂ) (x : ℝ) (hd : d ≠ 0) (hx : 4 ≤ x)
    {V : Transverse → ℂ} (hV : ContDiffAt ℝ 4 V 0)
    (hp : complexModalEquation x V =ᶠ[𝓝 0] 0)
    (h0 : diskCoeff (complexDiskTaylor (unnormalizedModalStrength d x V) 3) 0 0 = 0)
    (h1 : diskCoeff (complexDiskTaylor (unnormalizedModalStrength d x V) 3) 1 0 = 0)
    (h2 : diskCoeff (complexDiskTaylor (unnormalizedModalStrength d x V) 3) 0 1 = 0) :
    let F := meridionalPartial V 0 0 / d
    let G := meridionalPartial V 1 0 / d
    let g := diskStrengthJet (complexDiskTaylor (unnormalizedModalStrength d x V) 3)
    144/34 * (Complex.normSq F + Complex.normSq G) ≤
      rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) :=
  (all_modes_bound x hx _ _).trans (vacuum_bounds_of_modalPotential d x hd hx hV hp h0 h1 h2).2.2

/-- Divergence of an angular mode expressed in cylindrical covector
components. The toroidal covector coefficient is R times the toroidal
Euclidean field component. -/
def modalCovectorDivergence (d : ℂ) (aR aZ aPhi : Transverse → ℂ) (w : Transverse) : ℂ :=
  meridionalPartial aR 0 w + aR w / (meridionalRadius w : ℂ) +
    meridionalPartial aZ 1 w + d*aPhi w / (meridionalRadius w : ℂ)^2

private theorem meridionalPartial_congr {U V : Transverse → ℂ} (h : U =ᶠ[𝓝 0] V) (i : Fin 2) :
    meridionalPartial U i =ᶠ[𝓝 0] meridionalPartial V i := by
  exact (h.fderiv (𝕜 := ℝ)).mono (fun _ hy =>
    congrArg (fun L : Transverse →L[ℝ] ℂ => L (transverseBasis i)) hy)

/-- The nonzero angular mode of a closed cylindrical magnetic covector has
a scalar potential on the meridional disk. Closure and the solenoidal row
imply its genuine local scalar PDE. -/
theorem modalPotential_of_closed_divFree (d : ℂ) (x : ℝ) (hd : d ≠ 0) (hf : d^2 = -(x : ℂ))
    {aR aZ aPhi : Transverse → ℂ} (hPhi : ContDiffAt ℝ 4 aPhi 0)
    (hR : meridionalPartial aPhi 0 =ᶠ[𝓝 0] fun w => d*aR w)
    (hZ : meridionalPartial aPhi 1 =ᶠ[𝓝 0] fun w => d*aZ w)
    (hdiv : modalCovectorDivergence d aR aZ aPhi =ᶠ[𝓝 0] 0) :
    let V := fun w => aPhi w / d
    ContDiffAt ℝ 4 V 0 ∧ meridionalPartial V 0 =ᶠ[𝓝 0] aR ∧
      meridionalPartial V 1 =ᶠ[𝓝 0] aZ ∧ complexModalEquation x V =ᶠ[𝓝 0] 0 := by
  let V := fun w => aPhi w / d
  have hvr : meridionalPartial V 0 =ᶠ[𝓝 0] aR := by
    filter_upwards [eventually_smooth_nat (n := 4) hPhi, hR] with w hw hr
    rw [meridionalPartial_div d (hw.differentiableAt (by norm_num))]
    change meridionalPartial aPhi 0 w = d*aR w at hr
    rw [hr, mul_div_cancel_left₀ _ hd]
  have hvz : meridionalPartial V 1 =ᶠ[𝓝 0] aZ := by
    filter_upwards [eventually_smooth_nat (n := 4) hPhi, hZ] with w hw hz
    rw [meridionalPartial_div d (hw.differentiableAt (by norm_num))]
    change meridionalPartial aPhi 1 w = d*aZ w at hz
    rw [hz, mul_div_cancel_left₀ _ hd]
  refine ⟨hPhi.div_const d, hvr, hvz, ?_⟩
  filter_upwards [hdiv, hvr, meridionalPartial_congr hvr 0, meridionalPartial_congr hvz 1]
    with w hw hvrw hrrw hzzw
  change complexModalEquation x V w = 0
  unfold complexModalEquation
  rw [hvrw, hrrw, hzzw]
  have he : -(x : ℂ)*V w = d*aPhi w := by
    rw [← hf]
    dsimp [V]
    field_simp
  have hn : (-(x : ℂ)*V w)/(meridionalRadius w : ℂ)^2 =
      -((x : ℂ)*V w/(meridionalRadius w : ℂ)^2) := by rw [neg_mul, neg_div]
  rw [sub_eq_add_neg, ← hn, he]
  exact hw

/-- The nonzero mode's transport relation becomes the strength variation
in equation (vacuum-mode) throughout the local meridional disk. -/
theorem modalStrength_of_transport (d : ℂ) (x : ℝ) (hd : d ≠ 0) (hf : d^2 = -(x : ℂ))
    {V a : Transverse → ℂ}
    (htransport : (fun w => d*a w) =ᶠ[𝓝 0]
      fun w => (meridionalRadius w : ℂ)^2 * meridionalPartial V 0 w) :
    (fun w => d*V w / (meridionalRadius w : ℂ) - a w / (meridionalRadius w : ℂ)^2) =ᶠ[𝓝 0]
      unnormalizedModalStrength d x V := by
  filter_upwards [htransport, eventually_radius_ne_zero] with w ht hR
  exact fixedLabel_mode_strength d (meridionalRadius w : ℂ) (x : ℂ)
    (V w) (meridionalPartial V 0 w) (a w) hd (Complex.ofReal_ne_zero.mpr hR) hf ht

end
end GarrenBoozer.Vacuum
