import GarrenBoozer.Vacuum.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace GarrenBoozer.Vacuum

/-- The derivatives needed for the radial derivative of the modal Laplacian.
`RZZ` uses equality of mixed partials. The units are ordinary derivatives. -/
structure PotentialDerivatives (𝕜 : Type) where
  v : 𝕜
  r : 𝕜
  rr : 𝕜
  zz : 𝕜
  rrr : 𝕜
  rzz : 𝕜

namespace PotentialDerivatives

variable {𝕜 : Type} [Field 𝕜]

def lap (p : PotentialDerivatives 𝕜) (R x : 𝕜) : 𝕜 :=
  p.rr + p.r/R + p.zz - x*p.v/R^2

def lapR (p : PotentialDerivatives 𝕜) (R x : 𝕜) : 𝕜 :=
  p.rrr + p.rr/R - p.r/R^2 + p.rzz - x*p.r/R^2 + 2*x*p.v/R^3

/-- For the normalized potential `U = V/d`, the strength variation is
`g = -U_R - x*U/R`. -/
def strength (p : PotentialDerivatives 𝕜) (R x : 𝕜) : 𝕜 :=
  -p.r - x*p.v/R

def strengthR (p : PotentialDerivatives 𝕜) (R x : 𝕜) : 𝕜 :=
  -p.rr - x*p.r/R + x*p.v/R^2

def strengthRR (p : PotentialDerivatives 𝕜) (R x : 𝕜) : 𝕜 :=
  -p.rrr - x*p.rr/R + 2*x*p.r/R^2 - 2*x*p.v/R^3

def strengthZZ (p : PotentialDerivatives 𝕜) (R x : 𝕜) : 𝕜 :=
  -p.rzz - x*p.zz/R

/-- Inhomogeneous differential identity underlying eq. (vacuum-jet-identity). -/
theorem strength_identity (p : PotentialDerivatives 𝕜) (R x : 𝕜) (hR : R ≠ 0) :
    -(R^3 * (p.strengthRR R x + p.strengthZZ R x) + R^2 * p.strengthR R x +
      (x-1)*R*p.strength R x) =
    2*x*(x-1)*p.v + R^2*(x*p.lap R x + R*p.lapR R x) := by
  unfold strengthRR strengthZZ strengthR strength lap lapR
  field_simp
  ring

end PotentialDerivatives

/-- Ordinary coefficients of `U=V/d` through degree four at `(1,0)`. -/
structure PotentialJet (𝕜 : Type) where
  u00 : 𝕜
  u10 : 𝕜
  u01 : 𝕜
  u20 : 𝕜
  u11 : 𝕜
  u02 : 𝕜
  u30 : 𝕜
  u21 : 𝕜
  u12 : 𝕜
  u03 : 𝕜
  u40 : 𝕜
  u31 : 𝕜
  u22 : 𝕜
  u13 : 𝕜
  u04 : 𝕜

namespace PotentialJet

variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]

/-- Coefficients of `R²(U_RR+U_ZZ)+R U_R-xU`, with `R=1+ξ`. -/
structure Harmonic (x : 𝕜) (p : PotentialJet 𝕜) : Prop where
  c00 : 2*p.u20+2*p.u02+p.u10-x*p.u00 = 0
  c10 : 6*p.u30+2*p.u12+6*p.u20+4*p.u02+(1-x)*p.u10 = 0
  c01 : 2*p.u21+6*p.u03+p.u11-x*p.u01 = 0
  c20 : 12*p.u40+2*p.u22+15*p.u30+4*p.u12+(4-x)*p.u20+2*p.u02 = 0
  c11 : 6*p.u31+6*p.u13+6*p.u21+12*p.u03+(1-x)*p.u11 = 0
  c02 : 2*p.u22+12*p.u04+p.u12-x*p.u02 = 0

/-- Vanishing constant and linear terms of `-U_R-xU/R`. -/
structure LowerZero (x : 𝕜) (p : PotentialJet 𝕜) : Prop where
  c00 : p.u10 + x*p.u00 = 0
  c10 : 2*p.u20 + (x+1)*p.u10 = 0
  c01 : p.u11 + x*p.u01 = 0

/-- The quadratic and cubic coefficients of `-U_R-xU/R`. -/
def strength (x : 𝕜) (p : PotentialJet 𝕜) : Jets 𝕜 :=
  ⟨-3*p.u30-x*(p.u20-p.u10+p.u00), -2*p.u21-x*(p.u11-p.u01),
   -p.u12-x*p.u02, -4*p.u40-x*(p.u30-p.u20+p.u10-p.u00),
   -3*p.u31-x*(p.u21-p.u11+p.u01), -2*p.u22-x*(p.u12-p.u02),
   -p.u13-x*p.u03⟩

/-- All three physical constraint rows, derived by finite polynomial elimination. -/
theorem strength_rows (x : 𝕜) (p : PotentialJet 𝕜)
    (h : Harmonic x p) (l : LowerZero x p) :
    row1 (strength x p) = (x-1)*p.u10 ∧
    row2 (strength x p) = -(x-1)*x*p.u01 ∧
    row3 (strength x p) = -(x-1)*x*p.u10 := by
  obtain ⟨p0, pr, pz, prr, prz, _⟩ := h
  obtain ⟨g0, gr, gz⟩ := l
  have hu02 : 2*p.u02 = (x-1)*p.u10 := by
    linear_combination p0 - gr + g0
  have hu12 : p.u12 = -3*p.u30+(x+2)*p.u10 := by
    linear_combination pr/2 - 3*gr/2 - hu02
  have hu03 : 6*p.u03 = -2*p.u21+2*x*p.u01 := by
    linear_combination pz - gz
  refine ⟨?_,?_,?_⟩
  · unfold row1 strength
    linear_combination -hu12 - (x/2)*hu02 - (x/2)*gr - g0
  · unfold row2 strength
    linear_combination -(1/2)*prz + (2-x)*hu03/2 + gz/2
  · unfold row3 strength
    linear_combination -prr + (1-x)*hu12 + (1-x)*hu02 +
      (2-x)*gr - g0

/-- Normalized fourth-order potential data determined by four free Cauchy coefficients. -/
def fromCauchy (x F G f3 f4 h2 h3 : 𝕜) : PotentialJet 𝕜 :=
  let u20 := -(x+1)*F/2
  let u02 := (x-1)*F/2
  let u12 := -3*f3+(x+2)*F
  let u03 := (-h2+x*G)/3
  let u22 := -(12*f4+15*f3+4*u12+(4-x)*u20+2*u02)/2
  let u13 := -(6*h3+6*h2+12*u03+(1-x)*(-x*G))/6
  let u04 := (x*u02-2*u22-u12)/12
  ⟨-F/x, F, G, u20, -x*G, u02, f3, h2, u12, u03, f4, h3, u22, u13, u04⟩

theorem fromCauchy_compatible (x F G f3 f4 h2 h3 : 𝕜) (hx : x ≠ 0) :
    Harmonic x (fromCauchy x F G f3 f4 h2 h3) ∧
    LowerZero x (fromCauchy x F G f3 f4 h2 h3) := by
  have hdiv : x*(-F/x) = -F := by field_simp
  constructor <;> constructor <;> dsimp [fromCauchy]
  all_goals
    try rw [hdiv]
    ring

/-- Each vector satisfying the three constraint rows is realized by a fourth-order
formal harmonic jet. The radial and vertical Taylor derivatives are exactly `F,G`. -/
theorem realize_compatible_jet (x F G : 𝕜) (hx : x ≠ 0) (g : Jets 𝕜)
    (h1 : row1 g = (x-1)*F) (h2 : row2 g = -(x-1)*x*G)
    (h3 : row3 g = -(x-1)*x*F) :
    ∃ p : PotentialJet 𝕜, p.u10 = F ∧ p.u01 = G ∧
      Harmonic x p ∧ LowerZero x p ∧ strength x p = g := by
  let a := (-g.g20-x*(-(x+1)*F/2-F-F/x))/3
  let b := (-g.g30-x*(a+(x+1)*F/2+F+F/x))/4
  let c := (-g.g11-x*(-x*G-G))/2
  let d := (-g.g21-x*(c+x*G+G))/3
  let p := fromCauchy x F G a b c d
  obtain ⟨hp, hl⟩ := fromCauchy_compatible x F G a b c d hx
  have ga : (strength x p).g20 = g.g20 := by dsimp [strength,p,fromCauchy,a]; ring
  have gb : (strength x p).g30 = g.g30 := by dsimp [strength,p,fromCauchy,b]; ring
  have gc : (strength x p).g11 = g.g11 := by dsimp [strength,p,fromCauchy,c]; ring
  have gd : (strength x p).g21 = g.g21 := by dsimp [strength,p,fromCauchy,d]; ring
  obtain ⟨r1,r2,r3⟩ := strength_rows x p hp hl
  change row1 (strength x p) = (x-1)*F at r1
  change row2 (strength x p) = -(x-1)*x*G at r2
  change row3 (strength x p) = -(x-1)*x*F at r3
  unfold row1 at r1 h1
  unfold row2 at r2 h2
  unfold row3 at r3 h3
  have ge : (strength x p).g02 = g.g02 := by linear_combination r1 - h1 - ga
  have gf : (strength x p).g03 = g.g03 := by
    linear_combination (r2 - h2 - gc/2 - gd)/3
  have gg : (strength x p).g12 = g.g12 := by linear_combination r3 - h3 - 4*ga - 3*ge - 3*gb
  exact ⟨p,rfl,rfl,hp,hl, by
    cases h : strength x p
    cases g
    simp_all⟩

end PotentialJet
end GarrenBoozer.Vacuum
