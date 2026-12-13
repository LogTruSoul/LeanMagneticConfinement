import GarrenBoozer.NearAxis.TransverseInverse

namespace GarrenBoozer.NearAxis

open MvPolynomial

/-- A factor vanishing to positive order increases the order through
which two retained polynomial representatives agree. -/
theorem JetEq.mul_right_of_order {R : Type*} [CommRing R] {n m : ℕ}
    {p q r : DiskPolynomial R} (h : JetEq n p q) (hr : VanishesBelow m r) :
    JetEq (n+m) (p*r) (q*r) := by
  have hDiff : VanishesBelow (n+1) (p-q) := by
    intro a ha
    rw [coeff_sub,h a (by omega),sub_self]
  intro a ha
  have hz := (hDiff.mul hr) a (by omega)
  rwa [sub_mul,coeff_sub,sub_eq_zero] at hz

/-- The quadratic Taylor jet of the reciprocal squared normalized field
strength. The nonlinear remainder has transverse order at least three. -/
theorem quadratic_inverse_square_jet {K : Type*} [Field K]
    (L Q : DiskPolynomial K) (hL : VanishesBelow 1 L) (hQ : VanishesBelow 2 Q) :
    JetEq 2 (transverseInverse 2 ((1+L+Q)^2)) (1-2*L+3*L^2-2*Q) := by
  let p := (1+L+Q)^2
  let U := 1-2*L+3*L^2-2*Q
  have hLc : L.coeff 0 = 0 := hL 0 (by simp)
  have hQc : Q.coeff 0 = 0 := hQ 0 (by simp)
  have hp : p.coeff 0 = 1 := by
    change (constantCoeff : DiskPolynomial K →+* K) ((1+L+Q)^2) = 1
    rw [map_pow, map_add, map_add, map_one, show constantCoeff L = 0 from hLc,
      show constantCoeff Q = 0 from hQc]
    simp
  have hProduct : VanishesBelow 3 (U*p-1) := by
    have he : U*p-1 =
        (4+3*L+6*Q)*(L*L*L) - 6*(L*Q) + (-3-6*L+3*L^2-2*Q)*(Q*Q) := by
      dsimp [U,p]
      ring
    rw [he]
    exact ((((hL.mul hL).mul hL).mul_left _).sub ((hL.mul hQ).mul_left _)).add
      (((hQ.mul hQ).mono (by decide : 3 ≤ 2+2)).mul_left _)
  have hU : JetEq 2 (U*p) 1 := by
    intro a ha
    have h := hProduct a (by omega)
    rwa [coeff_sub, sub_eq_zero] at h
  exact transverseInverse_agrees (hp.symm ▸ one_ne_zero) hU

/-- The cubic reciprocal squared strength target has exactly the
manuscript's retained coefficients. -/
theorem cubic_inverse_square_jet {K : Type*} [Field K] (L Q H : DiskPolynomial K)
    (hL : VanishesBelow 1 L) (hQ : VanishesBelow 2 Q) (hH : VanishesBelow 3 H) :
    JetEq 3 (transverseInverse 3 ((1+(L+Q+H))^2))
      (1-2*L+3*L^2-2*Q-4*L^3+6*L*Q-2*H) := by
  let B := L+Q+H
  let p := (1+B)^2
  let U := 1-2*B+3*B^2-4*B^3
  let V := 1-2*L+3*L^2-2*Q-4*L^3+6*L*Q-2*H
  have hB : VanishesBelow 1 B :=
    (hL.add (hQ.mono (by decide : 1 ≤ 2))).add (hH.mono (by decide : 1 ≤ 3))
  have hB₀ : B.coeff 0 = 0 := hB 0 (by simp)
  have hp : p.coeff 0 = 1 := by
    change (constantCoeff : DiskPolynomial K →+* K) ((1+B)^2) = 1
    rw [map_pow,map_add,map_one,show constantCoeff B = 0 from hB₀]
    simp
  have hVU : VanishesBelow 4 (U-V) := by
    have he : U-V = 3*((Q+H)*(Q+H)+2*(L*H)) - 4*((Q+H)*(B*B+B*L+L*L)) := by
      dsimp [U,V,B]
      ring
    rw [he]
    have hS := hQ.add (hH.mono (by decide : 2 ≤ 3))
    have hT := ((hB.mul hB).add (hB.mul hL)).add (hL.mul hL)
    exact (((hS.mul hS).add ((hL.mul hH).mul_left _)).mul_left _).sub
      ((hS.mul hT).mul_left _)
  have hProduct : VanishesBelow 4 (U*p-1) := by
    have he : U*p-1 = (-5-4*B)*(B*B*(B*B)) := by dsimp [U,p]; ring
    rw [he]
    exact (((hB.mul hB).mul (hB.mul hB))).mul_left _
  have hU : JetEq 3 (U*p) 1 := by
    intro a ha
    have h := hProduct a (by omega)
    rwa [coeff_sub,sub_eq_zero] at h
  have hUV : JetEq 3 U V := by
    intro a ha
    have h := hVU a (by omega)
    rwa [coeff_sub,sub_eq_zero] at h
  have h := transverseInverse_agrees (hp.symm ▸ one_ne_zero) hU
  exact fun a ha => (h a ha).trans (hUV a ha)

end GarrenBoozer.NearAxis
