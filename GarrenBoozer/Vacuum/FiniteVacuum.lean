import GarrenBoozer.Vacuum.PoloidalRMS
import GarrenBoozer.Vacuum.PotentialJet

namespace GarrenBoozer.Vacuum

noncomputable section

/-- Theorem 2's three inequalities at the normalized modal potential-jet interface. -/
theorem vacuum_jet_bounds (x : ℝ) (hx : 4 ≤ x) (p : PotentialJet ℂ)
    (hp : p.Harmonic (x : ℂ)) (hl : p.LowerZero (x : ℂ)) :
    let g := p.strength (x : ℂ)
    (x-1)*‖p.u10‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖p.u01‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x p.u10 p.u01 ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) := by
  let g := p.strength (x : ℂ)
  obtain ⟨r1,r2,r3⟩ := p.strength_rows (x : ℂ) hp hl
  have r1' : row1 g = ((x-1 : ℝ) : ℂ)*p.u10 := by simpa using r1
  have r2' : row2 g = ((-(x-1)*x : ℝ) : ℂ)*p.u01 := by simpa using r2
  have r3' : row3 g = ((-(x-1)*x : ℝ) : ℂ)*p.u10 := by simpa using r3
  have hxm : 0 ≤ x-1 := by linarith
  have hxp : 0 ≤ x := by linarith
  dsimp only
  rw [quadratic_rms, cubic_rms]
  refine ⟨?_, ?_, joint_bound _ _ _ _ r1' r2' r3'⟩
  · have h := quadratic_bound g x p.u10 r1'
    rw [Complex.normSq_eq_norm_sq] at h
    apply (Real.le_sqrt (by positivity) (le_trans (by positivity) h)).mpr
    convert h using 1
    ring
  · intro hz
    have h := cubic_bound g x p.u01 hz r2'
    rw [Complex.normSq_eq_norm_sq] at h
    apply (Real.le_sqrt (by positivity) (le_trans (by positivity) h)).mpr
    convert h using 1
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)]
    ring

/-- Formal harmonic Cauchy data attain the joint minimum. -/
theorem vacuum_jet_joint_sharp (x : ℝ) (hx : x ≠ 0) (F G : ℂ) :
    ∃ p : PotentialJet ℂ, p.u10 = F ∧ p.u01 = G ∧ p.Harmonic (x : ℂ) ∧
      p.LowerZero (x : ℂ) ∧
      rmsSq (quadraticTrace (p.strength (x : ℂ))) +
        rmsSq (cubicTrace (p.strength (x : ℂ))) = optimalSq x F G := by
  obtain ⟨g,r1,r2,r3,hg⟩ := joint_jet_attainment x F G
  obtain ⟨p,hF,hG,hp,hl,heq⟩ := PotentialJet.realize_compatible_jet (x : ℂ) F G
    (Complex.ofReal_ne_zero.mpr hx) g (by simpa using r1) (by simpa using r2)
    (by simpa using r3)
  exact ⟨p,hF,hG,hp,hl,by rw [heq, quadratic_rms, cubic_rms, hg]⟩

/-- Vanishing strength coefficients through degree three forces the two
non-rigid displacement coefficients to vanish in the vacuum jet equations. -/
theorem vacuum_jet_rigidity (x : ℝ) (hx : 4 ≤ x) (p : PotentialJet ℂ)
    (hp : p.Harmonic (x : ℂ)) (hl : p.LowerZero (x : ℂ))
    (hzero : p.strength (x : ℂ) = ⟨0,0,0,0,0,0,0⟩) :
    p.u10 = 0 ∧ p.u01 = 0 := by
  obtain ⟨a,b,_⟩ := p.strength_rows (x : ℂ) hp hl
  have hxm : (x : ℂ)-1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    linarith
  have hxp : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [hzero] at a b
  simp only [row1, row2, add_zero, zero_div, mul_zero] at a b
  exact ⟨(mul_eq_zero.mp a.symm).resolve_left hxm,
    (mul_eq_zero.mp b.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr hxm) hxp)⟩

end
end GarrenBoozer.Vacuum
