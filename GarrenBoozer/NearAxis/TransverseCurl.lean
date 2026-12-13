import GarrenBoozer.NearAxis.TransverseJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra of the transverse covariant rows in Eqs. (10)–(12). -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

variable {K : Type*} [CommRing K]

abbrev uPoly : DiskPolynomial K := X 0
abbrev vPoly : DiskPolynomial K := X 1

def transverseCurl (A C₂ : DiskPolynomial K) : DiskPolynomial K := pderiv 0 C₂ - pderiv 1 A

/-- Any longitudinal shape term contributing a common scalar multiple of a
transverse gradient disappears from the curl, including the quartic `Z₄`. -/
theorem transverseCurl_add_gradient (A C₂ Z : DiskPolynomial K) (L : K) :
    transverseCurl (A + C L * pderiv 0 Z) (C₂ + C L * pderiv 1 Z) = transverseCurl A C₂ := by
  simp only [transverseCurl, map_add, pderiv_C_mul, pderiv_comm (0 : Fin 2) 1 Z]
  ring

/-- The two transverse components of the leading field-line tangent. The
third component is irrelevant to the curl of the leading transverse rows. -/
def leadingNormal (a b c a' w L τ : K) : DiskPolynomial K :=
  C (a' - L * τ * b) * uPoly + C (-L * τ * c - w * a) * vPoly

def leadingBinormal (a b c b' c' w L τ : K) : DiskPolynomial K :=
  C (b' + L * τ * a + w * c) * uPoly + C (c' - w * b) * vPoly

def linearCovariantU (a b c a' b' c' w L τ β I₂ T₀ : K) : DiskPolynomial K :=
  C a * leadingNormal a b c a' w L τ + C b * leadingBinormal a b c b' c' w L τ -
    C T₀ * (C β * uPoly - C I₂ * vPoly)

def linearCovariantV (a b c b' c' w L τ β I₂ T₀ : K) : DiskPolynomial K :=
  C c * leadingBinormal a b c b' c' w L τ - C T₀ * (C β * vPoly + C I₂ * uPoly)

theorem transverseCurl_linearCovariant (a b c a' b' c' w L τ β I₂ T₀ : K) :
    transverseCurl (linearCovariantU a b c a' b' c' w L τ β I₂ T₀)
      (linearCovariantV a b c b' c' w L τ β I₂ T₀) =
    C (c * b' - b * c' + 2 * L * τ * a * c + w * (a ^ 2 + b ^ 2 + c ^ 2) - 2 * T₀ * I₂) := by
  simp [transverseCurl, linearCovariantU, linearCovariantV, leadingNormal, leadingBinormal,
    pderiv_X, map_mul, map_sub, map_add, map_pow, map_ofNat, map_neg]
  ring

/-- The Riccati equation in a coefficient ring where the ellipse factors
are reciprocal. It also applies in the square-zero variation rings. -/
theorem riccati_of_linearCovariant_of_inverse (a c a' c' σ σ' w L τ β I₂ T₀ : K)
    (hInv : a*c = 1)
    (h : transverseCurl
      (linearCovariantU a (σ*c) c a' (σ'*c+σ*c') c' w L τ β I₂ T₀)
      (linearCovariantV a (σ*c) c (σ'*c+σ*c') c' w L τ β I₂ T₀) = 0) :
    σ'+w*(1+σ^2+a^4)-2*a^2*(T₀*I₂-L*τ) = 0 := by
  rw [transverseCurl_linearCovariant] at h
  have he := C_injective (Fin 2) K (h.trans C_0.symm)
  have hSquare : a^2*c^2 = 1 := by rw [← mul_pow, hInv, one_pow]
  linear_combination a^2*he - (σ'+w*σ^2+w)*hSquare - 2*L*τ*a^2*hInv

/-- The leading covariant rows imply Eq. (10) after inserting the elliptical
cross-section and its first toroidal derivative. -/
theorem riccati_of_linearCovariant {F : Type*} [Field F]
    (a a' σ σ' w L τ β I₂ B₀ : F) (ha : a ≠ 0)
    (h : transverseCurl
      (linearCovariantU a (σ / a) (1 / a) a' (σ' / a - σ * a' / a ^ 2)
        (-a' / a ^ 2) w L τ β I₂ (L / B₀))
      (linearCovariantV a (σ / a) (1 / a) (σ' / a - σ * a' / a ^ 2)
        (-a' / a ^ 2) w L τ β I₂ (L / B₀)) = 0) :
    σ' + w * (1 + σ ^ 2 + a ^ 4) - 2 * L * a ^ 2 * (I₂ / B₀ - τ) = 0 := by
  rw [transverseCurl_linearCovariant] at h
  have h₀ := C_injective (Fin 2) F (h.trans C_0.symm)
  convert congrArg (a ^ 2 * ·) h₀ using 1
  · field_simp [ha]
    ring
  · simp

/-- Changes to the degree-`n+2` transverse covariant rows when the free
binormal term `h u^(n+2)` is restored. Here `p u + (c' - wb)v` is the
first-order binormal component of the field-line tangent. -/
def freeBinormalShift (n : ℕ) (b c c' w h h' p : K) : DiskPolynomial K × DiskPolynomial K :=
  let D := C h' * uPoly ^ (n + 2) - C ((n + 2 : ℕ) * w * h) * uPoly ^ (n + 1) * vPoly
  (C b * D + C ((n + 2 : ℕ) * h) * uPoly ^ (n + 1) * (C p * uPoly + C (c' - w * b) * vPoly),
    C c * D)

/-- The restored binormal coefficient changes only the two monomials used
in Eq. (12). In particular the cubic `v²` closure is unaffected. -/
theorem transverseCurl_freeBinormalShift (n : ℕ) (b c c' w h h' p : K) :
    transverseCurl (freeBinormalShift n b c c' w h h' p).1
      (freeBinormalShift n b c c' w h h' p).2 =
    C ((n + 2 : ℕ) * (c * h' + (2 * b * w - c') * h)) * uPoly ^ (n + 1) -
      C ((n + 2 : ℕ) * (n + 1 : ℕ) * c * w * h) * uPoly ^ n * vPoly := by
  have htwo (j : Fin 2) : pderiv j (2 : DiskPolynomial K) = 0 := by
    simpa using (pderiv (R := K) j).map_natCast 2
  simp [freeBinormalShift, transverseCurl, pderiv_X,
    map_mul, map_sub, map_add, map_ofNat, map_natCast, htwo]
  ring

/-- The degree-two shape step gives the two rows of Eq. (12) with `n=2`. -/
theorem quadraticShapeClosure {F : Type*} [Field F] (F₁₀ F₀₁ b c c' w h h' p : F)
    (hden : 2 * c * w ≠ 0) :
    (C F₁₀ * uPoly + C F₀₁ * vPoly +
      transverseCurl (freeBinormalShift 0 b c c' w h h' p).1
        (freeBinormalShift 0 b c c' w h h' p).2 = 0) ↔
      h = F₀₁ / (2 * c * w) ∧ F₁₀ + 2 * (c * h' + (2 * b * w - c') * h) = 0 := by
  rw [transverseCurl_freeBinormalShift]
  simp only [Nat.zero_add, Nat.cast_ofNat, Nat.cast_one, mul_one, pow_one, pow_zero]
  constructor
  · intro heq
    have hx := congrArg (eval (![1, 0] : Fin 2 → F)) heq
    have hxy := congrArg (eval (![1, 1] : Fin 2 → F)) heq
    simp at hx hxy
    refine ⟨(eq_div_iff hden).mpr ?_, ?_⟩
    · linear_combination hx - hxy
    · exact hx
  · rintro ⟨hh, hx⟩
    have hh' := (eq_div_iff hden).mp hh
    have hP := congrArg (C : F →+* DiskPolynomial F) hh'
    have hX := congrArg (C : F →+* DiskPolynomial F) hx
    simp only [map_add, map_sub, map_mul, map_ofNat, map_zero] at hP hX ⊢
    linear_combination uPoly * hX - vPoly * hP

/-- The degree-three step also has the independent `v²` closure in Eq. (12). -/
theorem cubicShapeClosure {F : Type*} [Field F] (F₂₀ F₁₁ F₀₂ b c c' w h h' p : F)
    (hden : 6 * c * w ≠ 0) :
    (C F₂₀ * uPoly ^ 2 + C F₁₁ * uPoly * vPoly + C F₀₂ * vPoly ^ 2 +
      transverseCurl (freeBinormalShift 1 b c c' w h h' p).1
        (freeBinormalShift 1 b c c' w h h' p).2 = 0) ↔
      h = F₁₁ / (6 * c * w) ∧ F₂₀ + 3 * (c * h' + (2 * b * w - c') * h) = 0 ∧ F₀₂ = 0 := by
  rw [transverseCurl_freeBinormalShift]
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, pow_one]
  constructor
  · intro heq
    have hx := congrArg (eval (![1, 0] : Fin 2 → F)) heq
    have hy := congrArg (eval (![0, 1] : Fin 2 → F)) heq
    have hxy := congrArg (eval (![1, 1] : Fin 2 → F)) heq
    simp at hx hy hxy
    refine ⟨(eq_div_iff hden).mpr ?_, ?_, hy⟩
    · linear_combination hx + hy - hxy
    · exact hx
  · rintro ⟨hh, hx, rfl⟩
    have hP := congrArg (C : F →+* DiskPolynomial F) ((eq_div_iff hden).mp hh)
    have hX := congrArg (C : F →+* DiskPolynomial F) hx
    simp only [map_add, map_sub, map_mul, map_ofNat, map_zero, zero_mul, add_zero] at hP hX ⊢
    linear_combination uPoly ^ 2 * hX - uPoly * vPoly * hP

end

end GarrenBoozer.NearAxis
