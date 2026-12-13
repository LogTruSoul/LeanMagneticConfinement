import GarrenBoozer.NearAxis.PressureStrengthJet
import GarrenBoozer.NearAxis.PressureMean

namespace GarrenBoozer.NearAxis

open MvPolynomial

private theorem jetEq_of_vanishing_difference {K : Type*} [CommRing K] {p q : DiskPolynomial K}
    (h : VanishesBelow 3 (p-q)) : JetEq 2 p q := by
  intro i hi
  have hzero := h i (by omega)
  rwa [coeff_sub, sub_eq_zero] at hzero

private theorem angularDerivative_vanishesBelow_one {K : Type*} [CommRing K]
    (β : DiskPolynomial K) : VanishesBelow 1 (angularDerivative β) := by
  unfold angularDerivative
  have hu : VanishesBelow 1 (uPoly : DiskPolynomial K) :=
    vanishesBelow_of_homogeneous (isHomogeneous_X K (0 : Fin 2))
  have hv : VanishesBelow 1 (vPoly : DiskPolynomial K) :=
    vanishesBelow_of_homogeneous (isHomogeneous_X K (1 : Fin 2))
  exact (hu.mul (vanishesBelow_zero _)).sub (hv.mul (vanishesBelow_zero _))

private theorem jetEq_sub {K : Type*} [CommRing K] {a b c d : DiskPolynomial K}
    (h₁ : JetEq 2 a b) (h₂ : JetEq 2 c d) : JetEq 2 (a-c) (b-d) := by
  intro i hi
  rw [coeff_sub, coeff_sub, h₁ i hi, h₂ i hi]

private theorem metric_jet {L Q R : DiskPolynomial ℝ}
    (hL : VanishesBelow 1 L) (hQ : VanishesBelow 2 Q) (hR : VanishesBelow 2 R) :
    JetEq 2 ((1+R)*transverseInverse 2 ((1+L+Q)^2)) (1-2*L+3*L^2-2*Q+R) := by
  let U := 1-2*L+3*L^2-2*Q
  let V := -2*L+3*L^2-2*Q
  have hV : VanishesBelow 1 V := by
    have he : V = (0-2*L) + 3*(L*L) - 2*Q := by dsimp [V]; ring
    rw [he]
    exact (((VanishesBelow.zero 1).sub (hL.mul_left _)).add
      (((hL.mul hL).mono (by decide : 1 ≤ 1+1)).mul_left _)).sub
      ((hQ.mono (by decide : 1 ≤ 2)).mul_left _)
  have hT : JetEq 2 ((1+R)*U) (U+R) := by
    apply jetEq_of_vanishing_difference
    have he : (1+R)*U-(U+R) = R*V := by dsimp [U,V]; ring
    rw [he]
    exact hR.mul hV
  have hMul := (show JetEq 2 (1+R) (1+R) from fun _ _ => rfl).mul
    (quadratic_inverse_square_jet L Q hL hQ)
  exact fun i hi => (hMul i hi).trans (hT i hi)

/-- The physical pressure row expressed in normalized radial profile
coefficients gives exactly the manuscript's quadratic residual. Terms
dropped in this identity start at transverse order three. -/
theorem normalizedPressureResidual_matches_physical_jet
    (a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ : ℝ) (β : DiskPolynomial ℝ) :
    let q := uPoly^2+vPoly^2
    let L := C a*uPoly
    let Q := C (B₂₀+c)*uPoly^2+C (2*s)*uPoly*vPoly+C (B₂₀-c)*vPoly^2
    let pitch := C w+C ι₂*q
    let G' := C (2*G₂)+C (4*G₄)*q
    let I' := C (2*I₂)+C (4*I₄)*q
    let P' := C (2*p)+C (4*p₄)*q
    let metric := (1+C (G₂+w*I₂)*q)*transverseInverse 2 ((1+L+Q)^2)
    JetEq 2 (pitch*angularDerivative β-(G'+pitch*I')-P'*metric)
      (normalizedPressureResidual a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ β) := by
  intro q L Q pitch G' I' P' metric
  have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ (0 : Fin 2)
  have hv : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ (1 : Fin 2)
  have hu₂ : (uPoly^2 : DiskPolynomial ℝ).IsHomogeneous 2 := by
    simpa only [pow_two] using hu.mul hu
  have hv₂ : (vPoly^2 : DiskPolynomial ℝ).IsHomogeneous 2 := by
    simpa only [pow_two] using hv.mul hv
  have hq : VanishesBelow 2 q := vanishesBelow_of_homogeneous (hu₂.add hv₂)
  have hL : VanishesBelow 1 L := vanishesBelow_of_homogeneous (hu.C_mul a)
  have hQ : VanishesBelow 2 Q := vanishesBelow_of_homogeneous
    (((hu₂.C_mul (B₂₀+c)).add ((hu.C_mul (2*s)).mul hv)).add (hv₂.C_mul (B₂₀-c)))
  let T := 1-2*L+3*L^2-2*Q+C (G₂+w*I₂)*q
  have hMetric : JetEq 2 metric T := metric_jet hL hQ (hq.mul_left _)
  have hPitch : JetEq 2 (pitch*angularDerivative β) (C w*angularDerivative β) := by
    apply jetEq_of_vanishing_difference
    have he : pitch*angularDerivative β-C w*angularDerivative β =
        (C ι₂*q)*angularDerivative β := by dsimp only [pitch]; ring
    rw [he]
    exact (hq.mul_left _).mul (angularDerivative_vanishesBelow_one β)
  let profiles := C (2*(G₂+w*I₂))+C (4*G₄+4*w*I₄+2*I₂*ι₂)*q
  have hProfiles : JetEq 2 (G'+pitch*I') profiles := by
    apply jetEq_of_vanishing_difference
    have he : G'+pitch*I'-profiles = (C (4*ι₂*I₄))*(q*q) := by
      dsimp only [G',pitch,I',profiles]
      simp only [map_add,map_mul,map_ofNat]
      ring
    rw [he]
    exact ((hq.mul hq).mono (by decide : 3 ≤ 2+2)).mul_left _
  have he : C w*angularDerivative β-profiles-P'*T =
      normalizedPressureResidual a c s p p₄ w I₂ I₄ ι₂ G₂ G₄ B₂₀ β := by
    dsimp only [normalizedPressureResidual,L,Q,q,T,profiles,P']
    ring
  rw [← he]
  exact jetEq_sub (jetEq_sub hPitch hProfiles)
    ((show JetEq 2 P' P' from fun _ _ => rfl).mul hMetric)

end GarrenBoozer.NearAxis
