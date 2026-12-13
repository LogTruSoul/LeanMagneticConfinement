import GarrenBoozer.NearAxis.TransverseEvaluatorCoefficients

/-! Exact coefficient computations for the transverse polynomial operations in
the circular recurrence. Each coefficient is computed with finite natural-number
convolutions and does not inspect the support of a multivariate polynomial. -/

namespace GarrenBoozer.Generic.DiskCoefficientEvaluation

open NearAxis MvPolynomial

structure Coefficients (R : Type*) where
  coeff : ℕ → ℕ → R

variable {R S : Type*} [CommRing R]

def term (a : R) (r s : ℕ) : Coefficients R :=
  ⟨fun i j => if i=r ∧ j=s then a else 0⟩

def scalar (a : R) : Coefficients R := term a 0 0

def u : Coefficients R := term 1 1 0

def v : Coefficients R := term 1 0 1

instance : Zero (Coefficients R) := ⟨scalar 0⟩

instance (n : ℕ) [OfNat R n] : OfNat (Coefficients R) n := ⟨scalar (OfNat.ofNat n)⟩

instance : Add (Coefficients R) := ⟨fun p q => ⟨fun i j => p.coeff i j+q.coeff i j⟩⟩

instance : Neg (Coefficients R) := ⟨fun p => ⟨fun i j => -(p.coeff i j)⟩⟩

instance : Sub (Coefficients R) := ⟨fun p q => ⟨fun i j => p.coeff i j-q.coeff i j⟩⟩

instance : Mul (Coefficients R) := ⟨fun p q => ⟨fun i j =>
  ∑ r ∈ Finset.range (i+1) ×ˢ Finset.range (j+1), p.coeff r.1 r.2*q.coeff (i-r.1) (j-r.2)⟩⟩

private def power (p : Coefficients R) : ℕ → Coefficients R
  | 0 => scalar 1
  | n+1 => power p n*p

instance : Pow (Coefficients R) ℕ := ⟨power⟩

def homogeneous (n : ℕ) (p : Coefficients R) : Coefficients R :=
  ⟨fun i j => if i+j=n then p.coeff i j else 0⟩

def derivative (k : Fin 2) (p : Coefficients R) : Coefficients R :=
  ⟨fun i j => if k=0 then p.coeff (i+1) j*(i+1 : ℕ) else p.coeff i (j+1)*(j+1 : ℕ)⟩

def primitiveV (invSucc : ℕ → R) (p : Coefficients R) : Coefficients R :=
  ⟨fun i j => match j with | 0 => 0 | j+1 => p.coeff i j*invSucc j⟩

def mapCoefficients (f : R → S) (p : Coefficients R) : Coefficients S :=
  ⟨fun i j => f (p.coeff i j)⟩

/-- Store the rectangular part used by the next finite-order stage, with
the same coefficient rule on its complement. -/
def cache (n : ℕ) (p : Coefficients R) : Coefficients R :=
  let rows := Array.ofFn fun i : Fin (n+1) => Array.ofFn fun j : Fin (n+1) => p.coeff i j
  ⟨fun i j => match rows[i]? with
    | none => p.coeff i j
    | some r => match r[j]? with | none => p.coeff i j | some a => a⟩

noncomputable def ofPolynomial (p : DiskPolynomial R) : Coefficients R := ⟨transverseCoefficient p⟩

@[ext] theorem Coefficients.extensional {p q : Coefficients R} (h : ∀ i j, p.coeff i j=q.coeff i j) : p=q := by
  cases p with | mk p =>
    cases q with | mk q => exact congrArg Coefficients.mk (funext fun i => funext (h i))

@[simp] theorem cache_eq (n : ℕ) (p : Coefficients R) : cache n p=p := by
  ext i j
  by_cases hi : i ≤ n <;> by_cases hj : j ≤ n <;> simp [cache,Array.getElem?_ofFn,hi,hj]

@[simp] theorem ofPolynomial_coeff (p : DiskPolynomial R) (i j : ℕ) :
    (ofPolynomial p).coeff i j=transverseCoefficient p i j := rfl

@[simp] theorem ofPolynomial_term (a : R) (r s : ℕ) :
    ofPolynomial (monomial (Finsupp.single 0 r+Finsupp.single 1 s) a)=term a r s := by
  ext i j
  exact transverseCoefficient_monomial a r s i j

@[simp] theorem ofPolynomial_scalar (a : R) : ofPolynomial (C a)=scalar a := by
  ext i j
  exact transverseCoefficient_C a i j

@[simp] theorem ofPolynomial_u : ofPolynomial (uPoly : DiskPolynomial R)=u := by
  ext i j
  exact transverseCoefficient_u i j

@[simp] theorem ofPolynomial_v : ofPolynomial (vPoly : DiskPolynomial R)=v := by
  ext i j
  exact transverseCoefficient_v i j

@[simp] theorem ofPolynomial_zero : ofPolynomial (0 : DiskPolynomial R)=0 := by
  rw [← map_zero C,ofPolynomial_scalar]
  rfl

@[simp] theorem ofPolynomial_one : ofPolynomial (1 : DiskPolynomial R)=1 := by
  rw [← map_one C,ofPolynomial_scalar]
  rfl

@[simp] theorem ofPolynomial_nat (n : ℕ) [n.AtLeastTwo] :
    ofPolynomial (ofNat(n) : DiskPolynomial R)=ofNat(n) := by
  rw [← map_ofNat C,ofPolynomial_scalar]
  rfl

@[simp] theorem ofPolynomial_add (p q : DiskPolynomial R) : ofPolynomial (p+q)=ofPolynomial p+ofPolynomial q := by
  ext i j
  exact MvPolynomial.coeff_add _ _ _

@[simp] theorem ofPolynomial_neg (p : DiskPolynomial R) : ofPolynomial (-p) = -(ofPolynomial p) := by
  ext i j
  change transverseCoefficient (-p) i j = -transverseCoefficient p i j
  simp only [transverseCoefficient,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply]

@[simp] theorem ofPolynomial_sub (p q : DiskPolynomial R) : ofPolynomial (p-q)=ofPolynomial p-ofPolynomial q := by
  ext i j
  change transverseCoefficient (p-q) i j = transverseCoefficient p i j-transverseCoefficient q i j
  simp only [transverseCoefficient,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]

@[simp] theorem ofPolynomial_mul (p q : DiskPolynomial R) : ofPolynomial (p*q)=ofPolynomial p*ofPolynomial q := by
  ext i j
  exact transverseCoefficient_mul p q i j

@[simp] theorem ofPolynomial_pow (p : DiskPolynomial R) (n : ℕ) : ofPolynomial (p^n)=ofPolynomial p^n := by
  induction n with
  | zero => simp [show (ofPolynomial p)^0=(1 : Coefficients R) from rfl]
  | succ n ih => rw [pow_succ,ofPolynomial_mul,ih]; rfl

@[simp] theorem ofPolynomial_homogeneous (n : ℕ) (p : DiskPolynomial R) :
    ofPolynomial (homogeneousComponent n p)=homogeneous n (ofPolynomial p) := by
  ext i j
  exact transverseCoefficient_homogeneousComponent p n i j

@[simp] theorem ofPolynomial_derivative (k : Fin 2) (p : DiskPolynomial R) :
    ofPolynomial (pderiv k p)=derivative k (ofPolynomial p) := by
  ext i j
  fin_cases k
  · exact transverseCoefficient_pderiv_zero p i j
  · exact transverseCoefficient_pderiv_one p i j

@[simp] theorem ofPolynomial_primitive (invSucc : ℕ → R) (p : DiskPolynomial R) :
    ofPolynomial (primitiveVWith invSucc p)=primitiveV invSucc (ofPolynomial p) := by
  ext i j
  cases j with
  | zero => exact transverseCoefficient_primitiveVWith_zero invSucc p i
  | succ j => exact transverseCoefficient_primitiveVWith_succ invSucc p i j

@[simp] theorem ofPolynomial_map [CommRing S] (f : R →+* S) (p : DiskPolynomial R) :
    ofPolynomial (MvPolynomial.map f p)=mapCoefficients f (ofPolynomial p) := by
  ext i j
  exact MvPolynomial.coeff_map _ _ _

@[simp] theorem ofPolynomial_map_addMonoid [CommRing S] (f : R →+ S) (p : DiskPolynomial R) :
    ofPolynomial (AddMonoidAlgebra.map f p)=mapCoefficients f (ofPolynomial p) := by
  rfl

@[simp] theorem scalar_mul (a b : R) : scalar a*scalar b=scalar (a*b) := by
  simpa only [ofPolynomial_mul,ofPolynomial_scalar] using
    congrArg ofPolynomial ((C (σ:=Fin 2) : R →+* DiskPolynomial R).map_mul a b).symm

@[simp] theorem scalar_add (a b : R) : scalar a+scalar b=scalar (a+b) := by
  simpa only [ofPolynomial_add,ofPolynomial_scalar] using
    congrArg ofPolynomial ((C (σ:=Fin 2) : R →+* DiskPolynomial R).map_add a b).symm

@[simp] theorem zero_add_coefficients (q : Coefficients R) : 0+q=q := by
  ext i j
  change (if i=0 ∧ j=0 then 0 else 0)+q.coeff i j=q.coeff i j
  simp

end GarrenBoozer.Generic.DiskCoefficientEvaluation
