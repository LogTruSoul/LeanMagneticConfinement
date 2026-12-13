import GarrenBoozer.NearAxis.DiskPeano
import GarrenBoozer.NearAxis.DiskFluxTaylor
import GarrenBoozer.NearAxis.FrenetPolynomialRows

/-! Multiply finite Peano expansions before truncating, and transfer
pointwise geometric residuals to finite transverse polynomial identities. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Matrix Filter Asymptotics
open scoped Topology

/-- A polynomial representative of a finite raywise Peano jet. Polynomial
operations can be performed on the representatives before truncation. -/
def PeanoJet (n : ℕ) (f : Transverse → ℝ) (p : DiskPolynomial ℝ) : Prop :=
  DiskPeano n f (truncate n p)

variable {n : ℕ} {f g : Transverse → ℝ} {p q : DiskPolynomial ℝ}

private theorem truncate_add (n : ℕ) (p q : DiskPolynomial ℝ) :
    truncate n (p + q) = truncate n p + truncate n q := by
  ext d
  by_cases hd : d.degree ≤ n <;> simp [coeff_truncate, hd]

private theorem truncate_sub (n : ℕ) (p q : DiskPolynomial ℝ) :
    truncate n (p - q) = truncate n p - truncate n q := by
  ext d
  by_cases hd : d.degree ≤ n <;> simp [coeff_truncate, hd]

theorem PeanoJet.add (hf : PeanoJet n f p) (hg : PeanoJet n g q) :
    PeanoJet n (f + g) (p + q) := by
  unfold PeanoJet at *
  rw [truncate_add]
  exact hf.add hg

theorem PeanoJet.sub (hf : PeanoJet n f p) (hg : PeanoJet n g q) :
    PeanoJet n (f - g) (p - q) := by
  unfold PeanoJet at *
  rw [truncate_sub]
  exact hf.sub hg

theorem PeanoJet.mul (hf : PeanoJet n f p) (hg : PeanoJet n g q) :
    PeanoJet n (f * g) (p * q) := by
  unfold PeanoJet at *
  rw [← ((truncate_jetEq n p).mul (truncate_jetEq n q)).truncate_eq]
  exact hf.mul hg

theorem PeanoJet.poly (n : ℕ) (p : DiskPolynomial ℝ) :
    PeanoJet n (fun w => eval w p) p :=
  diskPeano_eval n p

theorem PeanoJet.coordinate (n : ℕ) (i : Fin 2) :
    PeanoJet n (fun w => w i) (X i) := by
  simpa only [eval_X] using PeanoJet.poly n (X i)

theorem DiskPeano.toPeanoJet (h : DiskPeano n f p) : PeanoJet n f p := by
  have he : truncate n p = p := by
    ext d
    by_cases hd : d.degree ≤ n
    · simp [coeff_truncate, hd]
    · simp only [coeff_truncate, hd, ↓reduceIte]
      exact (coeff_eq_zero_of_totalDegree_lt (h.1.trans_lt (lt_of_not_ge hd))).symm
  unfold PeanoJet
  rwa [he]

theorem PeanoJet.weaken {m : ℕ} (hf : PeanoJet m f p) (hn : n ≤ m) :
    PeanoJet n f p := by
  refine ⟨truncate_totalDegree_le n p, ?_⟩
  intro w hw
  have hpow : (fun r : ℝ => r^m) =O[𝓝[>] (0 : ℝ)] (fun r => r^n) := by
    rcases eq_or_lt_of_le hn with he | hlt
    · rw [he]
    · exact ((isLittleO_pow_pow (𝕜 := ℝ) hlt).mono nhdsWithin_le_nhds).isBigO
  have hrem := (hf.2 w hw).trans_isBigO hpow
  have htrunc : truncate n (truncate m p) = truncate n p :=
    (show JetEq n (truncate m p) p from fun d hd => truncate_jetEq m p d (hd.trans hn)).truncate_eq
  have hc := (diskPeano_eval n (truncate m p)).2 w hw
  rw [htrunc] at hc
  exact (hrem.add hc).congr_left (fun _ => sub_add_sub_cancel _ _ _)

theorem PeanoJet.congr_poly (hf : PeanoJet n f p) (he : JetEq n p q) : PeanoJet n f q := by
  unfold PeanoJet at *
  rwa [← he.truncate_eq]

/-- Division by a continuous nonvanishing denominator. The product
identity is checked on polynomial coefficients at the required order. -/
theorem PeanoJet.div (hf : PeanoJet n f p) (hg : PeanoJet n g q)
    (hcont : ContinuousAt g 0) (hg₀ : g 0 ≠ 0) {s : DiskPolynomial ℝ}
    (hs : JetEq n (s * q) p) : PeanoJet n (f / g) s := by
  have he : JetEq n (p - s * q) 0 := by
    intro d hd
    rw [coeff_sub, hs d hd, sub_self]
    rfl
  have hr : PeanoJet n (f - (fun w => eval w s) * g) 0 :=
    (hf.sub ((PeanoJet.poly n s).mul hg)).congr_poly he
  refine ⟨truncate_totalDegree_le n s, ?_⟩
  intro w hw
  have ht : Tendsto (fun r : ℝ => g (r • w)) (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := by
    have hl : ContinuousAt (fun r : ℝ => r • w) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    exact hcont.tendsto.comp
      (by simpa only [zero_smul] using (hl.continuousWithinAt (s := Set.Ioi 0)).tendsto)
  have hne : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), g (r • w) ≠ 0 :=
    ht.eventually (eventually_ne_nhds hg₀)
  have ho : (fun r : ℝ => f (r • w) - eval (r • w) s * g (r • w))
      =o[𝓝[>] (0 : ℝ)] (fun r => r^n) := by
    simpa [PeanoJet, truncate] using hr.2 w hw
  have hbig := (ht.inv₀ hg₀).isBigO_one ℝ
  have hl := (ho.mul_isBigO hbig).congr_right (fun _ => mul_one _)
  have hj : (fun r : ℝ => (f / g) (r • w) - eval (r • w) s)
      =o[𝓝[>] (0 : ℝ)] (fun r => r^n) := by
    refine hl.congr' ?_ EventuallyEq.rfl
    filter_upwards [hne] with r hrg
    simp only [Pi.div_apply]
    rw [sub_mul, mul_assoc, mul_inv_cancel₀ hrg, mul_one, div_eq_mul_inv]
  refine (hj.add ((diskPeano_eval n s).2 w hw)).congr_left (fun r => ?_)
  ring

theorem PeanoJet.const (n : ℕ) (a : ℝ) : PeanoJet n (fun _ => a) (C a) := by
  have he : truncate n (C a : DiskPolynomial ℝ) = C a := by
    ext d
    by_cases hd : d = 0
    · subst d
      simp [coeff_truncate]
    · simp [coeff_truncate, coeff_C, Ne.symm hd]
  unfold PeanoJet
  rw [he]
  exact ⟨(totalDegree_C a).trans_le (Nat.zero_le _), fun w _ => by simp⟩

theorem PeanoJet.eq_zero_of_rays (hf : PeanoJet n f p)
    (hz : ∀ w : Transverse, w ≠ 0 →
      (fun r : ℝ => f (r • w)) =ᶠ[𝓝[>] (0 : ℝ)] 0) : JetEq n p 0 := by
  have hzero := hf.eq_zero_of_vanishing hz
  intro d hd
  have hc := congrArg (fun r : DiskPolynomial ℝ => r.coeff d) hzero
  simpa only [coeff_truncate, hd, ↓reduceIte] using hc

def PeanoVector (n : ℕ) (F : Fin 3 → Transverse → ℝ) (P : ShapeVector ℝ) : Prop :=
  ∀ j, PeanoJet n (F j) (P j)

theorem PeanoVector.dot {F G : Fin 3 → Transverse → ℝ} {P Q : ShapeVector ℝ}
    (hF : PeanoVector n F P) (hG : PeanoVector n G Q) :
    PeanoJet n (F ⬝ᵥ G) (P ⬝ᵥ Q) := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact (((hF 0).mul (hG 0)).add ((hF 1).mul (hG 1))).add ((hF 2).mul (hG 2))

theorem PeanoVector.cross {F G : Fin 3 → Transverse → ℝ} {P Q : ShapeVector ℝ}
    (hF : PeanoVector n F P) (hG : PeanoVector n G Q) :
    PeanoVector n (F ⨯₃ G) (P ⨯₃ Q) := by
  intro j
  fin_cases j
  · exact ((hF 1).mul (hG 2)).sub ((hF 2).mul (hG 1))
  · exact ((hF 2).mul (hG 0)).sub ((hF 0).mul (hG 2))
  · exact ((hF 0).mul (hG 1)).sub ((hF 1).mul (hG 0))

/-- The pitch only needs the preceding transverse order, since it multiplies
the poloidal generator, which vanishes along the axis. -/
theorem PeanoVector.fieldLine {U V Φ : Fin 3 → Transverse → ℝ} {u v φ : ShapeVector ℝ}
    {pitch : Transverse → ℝ} {P : DiskPolynomial ℝ}
    (hU : PeanoVector (n+1) U u) (hV : PeanoVector (n+1) V v)
    (hΦ : PeanoVector (n+1) Φ φ) (hP : DiskPeano n pitch P) :
    PeanoVector (n+1)
      (fun j w => Φ j w + pitch w * w 0 * V j w - pitch w * w 1 * U j w)
      (fun j => φ j + (P*X 0)*v j - (P*X 1)*u j) := by
  intro j
  exact ((hΦ j).add (((hP.mul_coordinate 0).toPeanoJet).mul (hV j))).sub
    (((hP.mul_coordinate 1).toPeanoJet).mul (hU j))

/-- A regular covariant right-hand side uses the expansion of the product
of the current quotient and one coordinate. -/
theorem peanoCovariantRhs {T β currentCoordinate : Transverse → ℝ}
    {t b I : DiskPolynomial ℝ} (B₀ : ℝ) (i : Fin 2)
    (hT : PeanoJet (n+1) T t) (hβ : DiskPeano n β b)
    (hI : PeanoJet (n+1) currentCoordinate I) :
    PeanoJet (n+1) (fun w => T w * (B₀ * (β w * w i) + currentCoordinate w))
      (t * (C B₀ * (b * X i) + I)) :=
  hT.mul (((PeanoJet.const (n+1) B₀).mul (hβ.mul_coordinate i).toPeanoJet).add hI)

/-- The determinant residual is polynomial through any order for which
the three tangents and the regularized right-hand side have expansions. -/
theorem polynomialJacobian_of_pointwise {U V Φ : Fin 3 → Transverse → ℝ}
    {u v φ : ShapeVector ℝ} {rhs : Transverse → ℝ} {R : DiskPolynomial ℝ}
    (hU : PeanoVector n U u) (hV : PeanoVector n V v) (hΦ : PeanoVector n Φ φ)
    (hR : PeanoJet n rhs R)
    (h : ∀ w : Transverse, w ≠ 0 →
      (fun r : ℝ => ((U ⨯₃ V) ⬝ᵥ Φ - rhs) (r • w)) =ᶠ[𝓝[>] (0 : ℝ)] 0) :
    JetEq n ((u ⨯₃ v) ⬝ᵥ φ - R) 0 :=
  (((hU.cross hV).dot hΦ).sub hR).eq_zero_of_rays h

/-- The metric and each covariant residual are contractions of two
tangents, minus their respective regularized right-hand sides. -/
theorem polynomialContraction_of_pointwise {D E : Fin 3 → Transverse → ℝ}
    {d e : ShapeVector ℝ} {rhs : Transverse → ℝ} {R : DiskPolynomial ℝ}
    (hD : PeanoVector n D d) (hE : PeanoVector n E e) (hR : PeanoJet n rhs R)
    (h : ∀ w : Transverse, w ≠ 0 →
      (fun r : ℝ => (D ⬝ᵥ E - rhs) (r • w)) =ᶠ[𝓝[>] (0 : ℝ)] 0) :
    JetEq n (d ⬝ᵥ e - R) 0 :=
  ((hD.dot hE).sub hR).eq_zero_of_rays h

/-- At a fixed toroidal angle, transfer all four pointwise geometric rows to
the exact polynomial model used in the triangular recurrence. The input
expansions have cubic order for the tangents, quadratic order for the pitch,
and the retained order for each regularized scalar right-hand side. -/
theorem polynomialFrenetRows_of_pointwise (q : DiskJetData ℝ) (L κ τ : ℝ)
    {U V Φ : Fin 3 → Transverse → ℝ} {pitch : Transverse → ℝ} {P : DiskPolynomial ℝ}
    {J S A C₂ : Transverse → ℝ} {PJ PS PA PC : DiskPolynomial ℝ}
    (hU : PeanoVector 3 U (q.partial 0)) (hV : PeanoVector 3 V (q.partial 1))
    (hΦ : PeanoVector 3 Φ (q.toroidalTangent L κ τ)) (hP : DiskPeano 2 pitch P)
    (hJ : PeanoJet 2 J PJ) (hS : PeanoJet 3 S PS)
    (hA : PeanoJet 3 A PA) (hC : PeanoJet 3 C₂ PC)
    (hraw : let D : Fin 3 → Transverse → ℝ :=
        fun j w => Φ j w + pitch w * w 0 * V j w - pitch w * w 1 * U j w
      ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        ((U ⨯₃ V) ⬝ᵥ Φ) (r • w) = J (r • w) ∧
        (D ⬝ᵥ D) (r • w) = S (r • w) ∧
        (D ⬝ᵥ U) (r • w) = A (r • w) ∧
        (D ⬝ᵥ V) (r • w) = C₂ (r • w)) :
    JetEq 2 (q.rawJacobian L κ τ PJ) 0 ∧
      JetEq 3 (q.rawMetric L κ τ P PS) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P PA 0) 0 ∧
      JetEq 3 (q.rawCovariant L κ τ P PC 1) 0 := by
  let D : Fin 3 → Transverse → ℝ :=
    fun j w => Φ j w + pitch w * w 0 * V j w - pitch w * w 1 * U j w
  have hD : PeanoVector 3 D (q.fieldLine L κ τ P) := by
    have hp := PeanoVector.fieldLine hU hV hΦ hP
    have he : (fun j => q.toroidalTangent L κ τ j +
          (P * X 0) * q.partial 1 j - (P * X 1) * q.partial 0 j) = q.fieldLine L κ τ P := by
      funext j
      simp only [DiskJetData.fieldLine, DiskJetData.fieldLineChange, DiskJetData.toroidalTangent,
        Pi.add_apply, uPoly, vPoly]
      ring
    rw [he] at hp
    exact hp
  refine ⟨polynomialJacobian_of_pointwise (fun j => (hU j).weaken (by decide))
      (fun j => (hV j).weaken (by decide)) (fun j => (hΦ j).weaken (by decide)) hJ ?_,
    polynomialContraction_of_pointwise hD hD hS ?_,
    polynomialContraction_of_pointwise hD hU hA ?_,
    polynomialContraction_of_pointwise hD hV hC ?_⟩
  · exact fun w hw => (hraw w hw).mono (fun r hr => sub_eq_zero.mpr hr.1)
  · exact fun w hw => (hraw w hw).mono (fun r hr => sub_eq_zero.mpr hr.2.1)
  · exact fun w hw => (hraw w hw).mono (fun r hr => sub_eq_zero.mpr hr.2.2.1)
  · exact fun w hw => (hraw w hw).mono (fun r hr => sub_eq_zero.mpr hr.2.2.2)

end GarrenBoozer.NearAxis
