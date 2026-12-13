import GarrenBoozer.NearAxis.FrenetOffsetDerivatives

/-! Toroidal differentiation commutes with transverse Taylor extraction
when the spatial regularity includes one additional derivative. -/

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Filter Set
open scoped Topology Nat BigOperators

private theorem toroidal_slice_hasDerivAt (theta : ℝ) :
    HasDerivAt (fun t : ℝ => transverseSlice t 0) basisPhi theta := by
  change HasDerivAt ((fun _ : ℝ => transverseInclusion 0) + fun t => t • basisPhi) basisPhi theta
  simpa only [id_eq, zero_add, one_smul] using
    (hasDerivAt_const theta (transverseInclusion 0)).add ((hasDerivAt_id theta).smul_const basisPhi)

/-- One toroidal derivative of a transverse multilinear Taylor coefficient. -/
theorem hasDerivAt_iteratedFDeriv_transverseSlice {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : Vec3 ℝ → V} {theta : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ ((k : WithTop ℕ∞)+1) f (transverseSlice theta 0))
    (m : Fin k → Transverse) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k (f ∘ transverseSlice t) 0 m)
      (iteratedFDeriv ℝ k (fun w => fderiv ℝ f (transverseSlice theta w) basisPhi) 0 m) theta := by
  let a := transverseSlice theta 0
  let h := fun x => fderiv ℝ f x basisPhi
  let M := fun i => transverseInclusion (m i)
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec3 ℝ) V M
  have hfd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) a :=
    (hf.iteratedFDeriv_right (by rw [add_comm]) :
      ContDiffAt ℝ 1 _ a).differentiableAt (by norm_num)
  have ha := toroidal_slice_hasDerivAt theta
  have hA := A.hasFDerivAt.comp_hasDerivAt theta (hfd.hasFDerivAt.comp_hasDerivAt theta ha)
  have hg : ContDiffAt ℝ (k : WithTop ℕ∞) (fderiv ℝ f) a := hf.fderiv_right le_rfl
  have hL : ContDiffAt ℝ (k : WithTop ℕ∞) h a := hg.clm_apply contDiffAt_const
  have hderiv :
      fderiv ℝ (iteratedFDeriv ℝ k f) a basisPhi M =
        iteratedFDeriv ℝ k h a M := by
    let E := ContinuousLinearMap.apply ℝ V (basisPhi : Vec3 ℝ)
    have hc := E.iteratedFDeriv_comp_left hg (le_rfl : (k : WithTop ℕ∞) ≤ k)
    change _ = iteratedFDeriv ℝ k (E ∘ fderiv ℝ f) a M
    rw [hc]
    calc
      _ = iteratedFDeriv ℝ (k+1) f a (Fin.cons basisPhi M) :=
        (iteratedFDeriv_succ_apply_left (Fin.cons basisPhi M)).symm
      _ = iteratedFDeriv ℝ (k+1) f a (Fin.snoc M basisPhi) :=
        finiteDerivative_cons_eq_snoc hf basisPhi M
      _ = _ := by rw [iteratedFDeriv_succ_apply_right]; simp [E]
  have hres : HasDerivAt
      (fun t : ℝ => iteratedFDeriv ℝ k f (transverseSlice t 0) M)
      (iteratedFDeriv ℝ k (h ∘ transverseSlice theta) 0 m) theta := by
    rw [iteratedFDeriv_transverseSlice theta k hL m]
    change HasDerivAt _ (iteratedFDeriv ℝ k h a M) _
    rw [← hderiv]
    exact hA
  have hfinite : ((k : WithTop ℕ∞)+1) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    change (↑k + ↑(1 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← Nat.cast_add, ← WithTop.coe_natCast]
    exact fun he => ENat.natCast_ne_top (k+1) (WithTop.coe_injective he)
  have ht := hf.eventually hfinite
  apply hres.congr_of_eventuallyEq
  filter_upwards [ha.continuousAt.tendsto.eventually ht] with t ht
  exact iteratedFDeriv_transverseSlice t k (ht.of_le (by simp)) m

theorem coeff_diskTaylor_formula (f : Transverse → ℝ) (n : ℕ) (d : Fin 2 →₀ ℕ) :
    (diskTaylor f n).coeff d =
      ∑ k ∈ Finset.range (n+1), ∑ idx : Fin k → Fin 2,
        (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f 0 (fun j => Pi.single (idx j) 1) *
          (∏ j, (X (idx j) : DiskPolynomial ℝ)).coeff d := by
  simp only [diskTaylor, coeff_sum, multilinearDiagonalPolynomial, Finset.mul_sum,
    ← mul_assoc, ← map_mul, coeff_C_mul]

/-- The actual toroidal derivative of each Taylor coefficient is the
coefficient of the actual toroidal tangent. This holds at finite C^(n+1). -/
theorem hasDerivAt_diskTaylor_transverseSlice_coeff {f : Vec3 ℝ → ℝ} {theta : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ ((n : WithTop ℕ∞)+1) f (transverseSlice theta 0)) (d : Fin 2 →₀ ℕ) :
    HasDerivAt (fun t : ℝ => (diskTaylor (f ∘ transverseSlice t) n).coeff d)
      ((diskTaylor (fun w => fderiv ℝ f (transverseSlice theta w) basisPhi) n).coeff d) theta := by
  simp only [coeff_diskTaylor_formula]
  apply HasDerivAt.fun_sum
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkr : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hkn
  have hfₖ := hf.of_le (show (k : WithTop ℕ∞)+1 ≤ (n : WithTop ℕ∞)+1 by gcongr)
  apply HasDerivAt.fun_sum
  intro idx _
  exact ((hasDerivAt_iteratedFDeriv_transverseSlice hfₖ _).const_mul ((k ! : ℝ)⁻¹)).mul_const _

end GarrenBoozer.NearAxis
