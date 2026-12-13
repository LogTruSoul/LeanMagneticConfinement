import GarrenBoozer.NearAxis.PeanoResidualRows
import GarrenBoozer.NearAxis.DiskDerivativeTaylor

/-! The axis metric fixes the positive Frenet speed using flux values,
so variations of that speed have only the zero toroidal mode. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial Filter Asymptotics Matrix
open scoped Topology

noncomputable section

theorem DiskPeano.coeff_zero_of_continuous {n : ℕ} {f : Transverse → ℝ}
    {p : DiskPolynomial ℝ} (h : DiskPeano n f p) (hf : ContinuousAt f 0) :
    p.coeff 0 = f 0 := by
  let w := transverseBasis 0
  have hw : w ≠ 0 := by
    intro he
    have he' := congrFun he (0 : Fin 2)
    simp [w, transverseBasis] at he'
  have hr : ContinuousWithinAt (fun r : ℝ => r • w) (Set.Ioi 0) 0 :=
    (continuous_id.smul continuous_const : Continuous (fun r : ℝ => r • w)).continuousAt.continuousWithinAt
  have ht : Tendsto (fun r : ℝ => r • w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_smul] using hr.tendsto
  have hF := hf.tendsto.comp ht
  have hP : Tendsto (fun r : ℝ => eval (r • w) p) (𝓝[>] (0 : ℝ)) (𝓝 (eval 0 p)) := by
    simpa only [zero_smul] using (continuous_eval_diskRay p w).continuousAt.continuousWithinAt
      (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ)) |>.tendsto
  have hpow : Tendsto (fun r : ℝ => r^n) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ)^n)) :=
    (continuousAt_id.pow n).continuousWithinAt.tendsto
  have he := (h.2 w hw).tendsto_zero_of_tendsto hpow
  have hzero := tendsto_nhds_unique (hF.sub hP) he
  have hEval : eval (0 : Transverse) p = p.coeff 0 := by
    rw [MvPolynomial.eval_zero]
    rfl
  change f 0 - eval (0 : Transverse) p = 0 at hzero
  rw [hEval] at hzero
  exact (sub_eq_zero.mp hzero).symm

theorem PeanoJet.coeff_zero_of_continuous {n : ℕ} {f : Transverse → ℝ}
    {p : DiskPolynomial ℝ} (h : PeanoJet n f p) (hf : ContinuousAt f 0) :
    p.coeff 0 = f 0 := by
  have hd : DiskPeano n f (truncate n p) := h
  have hh := hd.coeff_zero_of_continuous hf
  rw [coeff_truncate] at hh
  simpa using hh

theorem axisSpeed_of_poloidalMetricJet (q : DiskJetData ℝ) (L κ τ g B₀ : ℝ)
    (pitch rhs : DiskPolynomial ℝ) (n : ℕ) (hq : q.VanishesBelow 1) (hL : 0 < L)
    (hRhs : rhs.coeff 0 = (g/B₀)^2) (hMetric : JetEq n (q.rawMetric L κ τ pitch rhs) 0) :
    L = |g/B₀| := by
  have h := hMetric (0 : Fin 2 →₀ ℕ) (by simp)
  have h₀ : constantCoeff (q.fieldLine L κ τ pitch 0) = 0 := by
    simpa [constantCoeff_eq] using q.fieldLine_coeff_axis hq L κ τ pitch 0
  have h₁ : constantCoeff (q.fieldLine L κ τ pitch 1) = 0 := by
    simpa [constantCoeff_eq] using q.fieldLine_coeff_axis hq L κ τ pitch 1
  have h₂ : constantCoeff (q.fieldLine L κ τ pitch 2) = L := by
    simpa [constantCoeff_eq] using q.fieldLine_coeff_axis hq L κ τ pitch 2
  change constantCoeff (q.rawMetric L κ τ pitch rhs) = 0 at h
  change constantCoeff rhs = (g/B₀)^2 at hRhs
  simp only [DiskJetData.rawMetric, dotProduct, Fin.sum_univ_three, map_sub, map_add, map_mul,
    h₀, h₁, h₂, zero_mul, zero_add, hRhs] at h
  have hs : L^2 = (g/B₀)^2 := by rw [pow_two L]; exact sub_eq_zero.mp h
  simpa only [abs_of_pos hL] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hs

end

end GarrenBoozer.NearAxis
