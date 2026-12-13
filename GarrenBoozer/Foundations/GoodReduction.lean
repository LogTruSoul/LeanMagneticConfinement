import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Common coefficients for an exact value and its reduction.
The source ring is localized only at denominators with nonzero residue. -/

namespace GarrenBoozer

noncomputable section

variable {A K S : Type*} [CommRing A] [Field K] [Field S]

local instance (reduce : A →+* S) : (RingHom.ker reduce).IsPrime :=
  RingHom.ker_isPrime reduce

abbrev GoodReductionRing (reduce : A →+* S) :=
  Localization.AtPrime (RingHom.ker reduce)

namespace GoodReductionRing

variable (reduce : A →+* S)

private theorem good_denominator (a : (RingHom.ker reduce).primeCompl) : reduce a ≠ 0 :=
  RingHom.mem_ker.not.mp (Ideal.mem_primeCompl_iff.mp a.property)

def residue : GoodReductionRing reduce →+* S :=
  IsLocalization.lift (M := (RingHom.ker reduce).primeCompl) (g := reduce) fun a =>
    isUnit_iff_ne_zero.mpr (good_denominator reduce a)

@[simp] theorem residue_algebraMap (a : A) :
    residue reduce (algebraMap A (GoodReductionRing reduce) a) = reduce a :=
  IsLocalization.lift_eq _ a

/-- The same localized coefficient has a characteristic-zero
interpretation when the original ring embeds there. -/
def exactValue (f : A →+* K) (hf : Function.Injective f) :
    GoodReductionRing reduce →+* K :=
  IsLocalization.lift (M := (RingHom.ker reduce).primeCompl) (g := f) fun a => isUnit_iff_ne_zero.mpr <| by
    intro ha
    have hz : (a : A) = 0 := hf (ha.trans (map_zero f).symm)
    exact good_denominator reduce a (by rw [hz,map_zero])

@[simp] theorem exactValue_algebraMap (f : A →+* K) (hf : Function.Injective f) (a : A) :
    exactValue reduce f hf (algebraMap A (GoodReductionRing reduce) a) = f a :=
  IsLocalization.lift_eq _ a

theorem exactValue_injective (f : A →+* K) (hf : Function.Injective f) :
    Function.Injective (exactValue reduce f hf) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (RingHom.ker reduce).primeCompl x
  have ha := congrArg (exactValue reduce f hf) he
  simp only [map_mul,exactValue_algebraMap,hx,zero_mul] at ha
  have hz : a = 0 := hf (ha.symm.trans (map_zero f).symm)
  rw [hz,map_zero] at he
  exact ((IsLocalization.map_units (GoodReductionRing reduce) b).mul_left_eq_zero.mp he)

theorem isUnit_of_residue_ne_zero (x : GoodReductionRing reduce) (hx : residue reduce x ≠ 0) :
    IsUnit x := by
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (RingHom.ker reduce).primeCompl x
  have ha := congrArg (residue reduce) he
  simp only [map_mul,residue_algebraMap] at ha
  have ha' : reduce a ≠ 0 := ha ▸ mul_ne_zero hx (good_denominator reduce b)
  have hu : IsUnit (algebraMap A (GoodReductionRing reduce) a) :=
    IsLocalization.map_units (M := (RingHom.ker reduce).primeCompl) _
      ⟨a,Ideal.mem_primeCompl_iff.mpr (RingHom.mem_ker.not.mpr ha')⟩
  exact isUnit_of_mul_isUnit_left (he ▸ hu)

def inverse (x : GoodReductionRing reduce) (hx : residue reduce x ≠ 0) :
    GoodReductionRing reduce :=
  ↑(isUnit_of_residue_ne_zero reduce x hx).unit⁻¹

@[simp] theorem map_inverse (x : GoodReductionRing reduce) (hx : residue reduce x ≠ 0)
    (f : GoodReductionRing reduce →+* K) :
    f (inverse reduce x hx) = (f x)⁻¹ := by
  let u := (isUnit_of_residue_ne_zero reduce x hx).unit
  change f (↑u⁻¹) = (f x)⁻¹
  calc
    _ = ↑((u.map f.toMonoidHom)⁻¹) := rfl
    _ = (f (↑u))⁻¹ := Units.val_inv_eq_inv_val _
    _ = _ := by rw [show (↑u : GoodReductionRing reduce) = x from IsUnit.unit_spec _]

theorem exactValue_ne_zero_of_residue_ne_zero (f : A →+* K) (hf : Function.Injective f)
    {x : GoodReductionRing reduce} (hx : residue reduce x ≠ 0) : exactValue reduce f hf x ≠ 0 :=
  isUnit_iff_ne_zero.mp ((isUnit_of_residue_ne_zero reduce x hx).map _)

def fraction (a b : A) (hb : reduce b ≠ 0) : GoodReductionRing reduce :=
  algebraMap A _ a * inverse reduce (algebraMap A _ b) (by simpa using hb)

@[simp] theorem residue_fraction (a b : A) (hb : reduce b ≠ 0) :
    residue reduce (fraction reduce a b hb) = reduce a / reduce b := by
  simp [fraction,div_eq_mul_inv]

@[simp] theorem exactValue_fraction (f : A →+* K) (hf : Function.Injective f) (a b : A)
    (hb : reduce b ≠ 0) : exactValue reduce f hf (fraction reduce a b hb) = f a / f b := by
  simp [fraction,div_eq_mul_inv]

end GoodReductionRing

end

end GarrenBoozer
