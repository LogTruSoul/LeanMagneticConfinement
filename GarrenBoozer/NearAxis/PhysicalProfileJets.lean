import GarrenBoozer.NearAxis.TransverseInverse

/-! Finite transverse right-hand side expansions for the geometric Boozer
rows. Profiles use rescaled q, so the physical restriction is q ≥ 0. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Set

theorem DiskPeano.mul_radiusSquared {f : Transverse → ℝ} {p : DiskPolynomial ℝ} {n : ℕ}
    (h : DiskPeano n f p) :
    DiskPeano (n+2) (fun w => f w * diskRadiusSquared w) (p*radiusSquaredPolynomial) := by
  have h₀ := (h.mul_coordinate 0).mul_coordinate 0
  have h₁ := (h.mul_coordinate 1).mul_coordinate 1
  convert h₀.add h₁ using 1
  · funext w
    simp [diskRadiusSquared]
    ring
  · simp [radiusSquaredPolynomial]
    ring

noncomputable section

/-- The circular profile combination H = G + ιI has a quartic transverse
expansion even when ι has only one flux derivative. The product is computed
using the regular quotient I/q and the known factor q. -/
theorem diskPeano_ghProfile {G I ι : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hG : ContDiffOn ℝ 2 G (Icc 0 a)) (hI : ContDiffOn ℝ 2 I (Icc 0 a))
    (hι : ContDiffOn ℝ 1 ι (Icc 0 a)) (hI₀ : I 0 = 0) :
    let q := radiusSquaredPolynomial
    let g := C (G 0) + C (iteratedDerivWithin 1 G (Icc 0 a) 0)*q +
      C (iteratedDerivWithin 2 G (Icc 0 a) 0 / 2)*q^2
    let j := C (iteratedDerivWithin 1 I (Icc 0 a) 0) +
      C (iteratedDerivWithin 2 I (Icc 0 a) 0 / 2)*q
    let p := C (ι 0) + C (iteratedDerivWithin 1 ι (Icc 0 a) 0)*q
    DiskPeano 4 (fun w => G (diskRadiusSquared w) + ι (diskRadiusSquared w)*I (diskRadiusSquared w))
      (g+(truncate 2 (p*j))*q) := by
  intro q g j p
  have hQ := diskPeano_of_linear_flux ha (fluxRatio_littleO ha hI hI₀)
  have hP := diskPeano_firstOrderFluxProfile ha hι
  have hproduct := ((hP.mul hQ).mul_radiusSquared)
  have hsum := (diskPeano_secondOrderFluxProfile ha hG).add hproduct
  convert hsum using 1
  funext w
  let s := diskRadiusSquared w
  change G s + ι s * I s = G s + (ι s * (I s/s))*s
  by_cases h : s = 0
  · simp [h, hI₀]
  · rw [mul_assoc, div_mul_cancel₀ _ h]

/-- The metric target (H/b)^2 and the flux Jacobian target B₀ H/b²
have actual finite jets from the strength and profile jets. -/
theorem geometry_target_peano {n : ℕ} {H b : Transverse → ℝ} {p q : DiskPolynomial ℝ}
    (hH : PeanoJet n H p) (hb : PeanoJet n b q) (hcont : ContinuousAt b 0)
    (hb₀ : b 0 ≠ 0) (hq₀ : q.coeff 0 ≠ 0) (B₀ : ℝ) :
    let T := p*transverseInverse n (q*q)
    let S := p*transverseInverse n q
    PeanoJet n (fun w => (H w/b w)^2) (S*S) ∧
      PeanoJet n (fun w => B₀*(H w/(b w)^2)) (C B₀*T) := by
  intro T S
  have hS := hH.div_by_transverseInverse hb hcont hb₀ hq₀
  have hq₂ : (q*q).coeff 0 ≠ 0 := by
    change constantCoeff (q*q) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hq₀ hq₀
  have hT := hH.div_by_transverseInverse (hb.mul hb)
    (hcont.mul hcont) (mul_ne_zero hb₀ hb₀) hq₂
  refine ⟨?_, ?_⟩
  · change PeanoJet n (fun w => (H w/b w)^2) ((p*transverseInverse n q)*(p*transverseInverse n q))
    rw [show (fun w => (H w/b w)^2) = (H/b)*(H/b) by funext w; simp [pow_two]]
    exact hS.mul hS
  · rw [show (fun w => B₀*(H w/(b w)^2)) = (fun _ => B₀)*(H/(b*b)) by
      funext w
      simp [pow_two]]
    exact (PeanoJet.const n B₀).mul hT

/-- The cubic covariant targets use only a quadratic Peano jet of β and a
one-sided C² current profile. Regularity of the quotient times a coordinate
accounts for the cubic term. -/
theorem covariant_targets_peano {T β : Transverse → ℝ} {t : DiskPolynomial ℝ}
    {I : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (B₀ : ℝ)
    (hT : PeanoJet 3 T t) (hβ : ContDiffAt ℝ 2 β 0)
    (hI : ContDiffOn ℝ 2 I (Icc 0 a)) (hI₀ : I 0 = 0) :
    let q := radiusSquaredPolynomial
    let i := C (iteratedDerivWithin 1 I (Icc 0 a) 0) +
      C (iteratedDerivWithin 2 I (Icc 0 a) 0 / 2)*q
    let b := diskTaylor β 2
    PeanoJet 3 (fun w => T w*(B₀*β w*w 0-I (diskRadiusSquared w)*w 1/(diskRadiusSquared w)))
      (t*(C B₀*(b*X 0)-i*X 1)) ∧
    PeanoJet 3 (fun w => T w*(B₀*β w*w 1+I (diskRadiusSquared w)*w 0/(diskRadiusSquared w)))
      (t*(C B₀*(b*X 1)+i*X 0)) := by
  intro q i b
  have hB := diskPeano_diskTaylor hβ
  have hU := (diskPeano_currentQuotient_times_coordinate ha hI hI₀ 0).toPeanoJet
  have hV := (diskPeano_currentQuotient_times_coordinate ha hI hI₀ 1).toPeanoJet
  have hneg := (PeanoJet.const 3 (-1)).mul hV
  have hfirst := peanoCovariantRhs B₀ 0 hT hB hneg
  have hsecond := peanoCovariantRhs B₀ 1 hT hB hU
  constructor
  · convert hfirst using 1
    · funext w
      simp only [Pi.mul_apply, div_eq_mul_inv]
      ring
    · simp only [map_neg, map_one]
      ring
  · convert hsecond using 1
    funext w
    simp only [div_eq_mul_inv]
    ring

end

end GarrenBoozer.NearAxis
