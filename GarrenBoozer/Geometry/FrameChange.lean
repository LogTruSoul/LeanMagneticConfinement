import GarrenBoozer.Geometry.BoozerDisk

/-! Euclidean contractions and oriented volume in an orthonormal
normal–binormal–tangent frame. -/

namespace GarrenBoozer.Geometry

open Matrix

variable {K : Type*} [Field K]

/-- The columns of F are the normal, binormal, and tangent, in that order. -/
def TangentFrame.changeBasis (F : Matrix (Fin 3) (Fin 3) K)
    (e : TangentFrame K) : TangentFrame K :=
  ⟨F *ᵥ e.eU, F *ᵥ e.eV, F *ᵥ e.ePhi⟩

theorem orthogonal_basis_dot (F : Matrix (Fin 3) (Fin 3) K) (hF : Fᵀ * F = 1)
    (u v : Vec3 K) : (F *ᵥ u) ⬝ᵥ (F *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hF, one_mulVec]

theorem oriented_basis_volume (F : Matrix (Fin 3) (Fin 3) K) (hF : F.det = 1)
    (u v w : Vec3 K) :
    ((F *ᵥ u) ⨯₃ (F *ᵥ v)) ⬝ᵥ (F *ᵥ w) = (u ⨯₃ v) ⬝ᵥ w := by
  rw [dotProduct_comm, triple_product_eq_det, dotProduct_comm (u ⨯₃ v), triple_product_eq_det]
  have hr : Matrix.of ![F *ᵥ w, F *ᵥ u, F *ᵥ v] = Matrix.of ![w, u, v] * Fᵀ := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  change (Matrix.of ![F *ᵥ w, F *ᵥ u, F *ᵥ v]).det = (Matrix.of ![w, u, v]).det
  rw [hr, det_mul, det_transpose, hF, mul_one]

theorem TangentFrame.changeBasis_D (F : Matrix (Fin 3) (Fin 3) K) (e : TangentFrame K)
    (c : DiskCoordinates K) : (e.changeBasis F).D c = F *ᵥ (e.D c) := by
  unfold TangentFrame.D TangentFrame.lift TangentFrame.changeBasis
  simp only [mulVec_add, mulVec_smul]

/-- The first four raw Boozer residuals have the same left-hand contractions
in chart coordinates resolved in an oriented orthonormal frame. -/
theorem TangentFrame.changeBasis_rows (F : Matrix (Fin 3) (Fin 3) K) (hF : Fᵀ * F = 1)
    (ho : F.det = 1) (e : TangentFrame K) (c : DiskCoordinates K) :
    (e.changeBasis F).jacobian = e.jacobian ∧
      (e.changeBasis F).D c ⬝ᵥ (e.changeBasis F).D c = e.D c ⬝ᵥ e.D c ∧
      (e.changeBasis F).D c ⬝ᵥ (e.changeBasis F).eU = e.D c ⬝ᵥ e.eU ∧
      (e.changeBasis F).D c ⬝ᵥ (e.changeBasis F).eV = e.D c ⬝ᵥ e.eV := by
  refine ⟨oriented_basis_volume F ho _ _ _, ?_⟩
  rw [e.changeBasis_D]
  exact ⟨orthogonal_basis_dot F hF _ _, orthogonal_basis_dot F hF _ _,
    orthogonal_basis_dot F hF _ _⟩

end GarrenBoozer.Geometry
