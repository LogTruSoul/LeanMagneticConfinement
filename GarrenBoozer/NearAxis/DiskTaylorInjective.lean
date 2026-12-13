import GarrenBoozer.NearAxis.DiskTaylorDerivative

namespace GarrenBoozer.NearAxis

open MvPolynomial

/-- Equality of ordinary transverse Taylor polynomials implies equality
of the actual finite spatial Fréchet derivatives. Differentiating a
Taylor polynomial consumes exactly one input degree. -/
theorem diskTaylor_iteratedFDeriv_eq {f g : Transverse → ℝ} {n k : ℕ}
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0)
    (h : diskTaylor f n = diskTaylor g n) (hk : k ≤ n) :
    iteratedFDeriv ℝ k f 0 = iteratedFDeriv ℝ k g 0 := by
  induction k generalizing n f g with
  | zero =>
      have h0 := congrArg (fun p : DiskPolynomial ℝ => p.coeff 0) h
      rw [diskTaylor_coeff_zero,diskTaylor_coeff_zero] at h0
      apply ContinuousMultilinearMap.ext
      intro m
      simpa using h0
  | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
          have hf' : ContDiffAt ℝ ((n : WithTop ℕ∞)+1) f 0 := by exact_mod_cast hf
          have hg' : ContDiffAt ℝ ((n : WithTop ℕ∞)+1) g 0 := by exact_mod_cast hg
          have hfD := hf'.fderiv_right (le_rfl : (n : WithTop ℕ∞)+1 ≤ (n : WithTop ℕ∞)+1)
          have hgD := hg'.fderiv_right (le_rfl : (n : WithTop ℕ∞)+1 ≤ (n : WithTop ℕ∞)+1)
          let L (i : Fin 2) := ContinuousLinearMap.apply ℝ ℝ (transverseBasis i)
          have hb (i : Fin 2) : iteratedFDeriv ℝ k (transversePartial f i) 0 =
              iteratedFDeriv ℝ k (transversePartial g i) 0 := by
            apply ih ((L i).contDiff.contDiffAt.comp 0 hfD) ((L i).contDiff.contDiffAt.comp 0 hgD) ?_
              (Nat.le_of_succ_le_succ hk)
            change diskTaylor (transversePartial f i) n = diskTaylor (transversePartial g i) n
            rw [diskTaylor_transversePartial hf',diskTaylor_transversePartial hg',h]
          have hEval (i : Fin 2) (a : Fin k → Transverse) :
              iteratedFDeriv ℝ k (fderiv ℝ f) 0 a (transverseBasis i) =
                iteratedFDeriv ℝ k (fderiv ℝ g) 0 a (transverseBasis i) := by
            have hd := hb i
            change iteratedFDeriv ℝ k (L i ∘ fderiv ℝ f) 0 =
              iteratedFDeriv ℝ k (L i ∘ fderiv ℝ g) 0 at hd
            have hkn : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.le_of_succ_le_succ hk
            rw [(L i).iteratedFDeriv_comp_left hfD hkn,(L i).iteratedFDeriv_comp_left hgD hkn] at hd
            exact congrArg (fun D : Transverse [×k]→L[ℝ] ℝ => D a) hd
          have hMaps : iteratedFDeriv ℝ k (fderiv ℝ f) 0 = iteratedFDeriv ℝ k (fderiv ℝ g) 0 := by
            apply ContinuousMultilinearMap.ext
            intro a
            apply ContinuousLinearMap.ext
            intro v
            have hv : v = v 0 • transverseBasis 0 + v 1 • transverseBasis 1 := by
              ext i
              fin_cases i <;> simp [transverseBasis]
            calc
              _ = iteratedFDeriv ℝ k (fderiv ℝ f) 0 a (v 0 • transverseBasis 0 + v 1 • transverseBasis 1) :=
                congrArg (iteratedFDeriv ℝ k (fderiv ℝ f) 0 a) hv
              _ = iteratedFDeriv ℝ k (fderiv ℝ g) 0 a (v 0 • transverseBasis 0 + v 1 • transverseBasis 1) := by
                simp only [map_add,map_smul,hEval]
              _ = _ := congrArg (iteratedFDeriv ℝ k (fderiv ℝ g) 0 a) hv.symm
          rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right,
            Function.comp_apply,Function.comp_apply,hMaps]

end GarrenBoozer.NearAxis
