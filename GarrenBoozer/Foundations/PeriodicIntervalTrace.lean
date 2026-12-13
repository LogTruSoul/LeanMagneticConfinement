import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GarrenBoozer

open AddCircle Set

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def intervalStart (T : ℝ) (hT : 0 < T) : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩

private def intervalEnd (T : ℝ) (hT : 0 < T) : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩

private def correctedAngularLift (T : ℝ) (hT : 0 < T) (f : C(Icc (0 : ℝ) T,V)) (t : ℝ) : V :=
  if ht : t ∈ Icc (0 : ℝ) T then
    f ⟨t, ht⟩ - (t/T) • (f (intervalEnd T hT) - f (intervalStart T hT))
  else 0

private theorem correctedAngularLift_continuousOn (T : ℝ) (hT : 0 < T) (f : C(Icc (0 : ℝ) T,V)) :
    ContinuousOn (correctedAngularLift T hT f) (Icc (0 : ℝ) T) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc : Continuous (fun t : Icc (0 : ℝ) T =>
      f t - (t.val/T) • (f (intervalEnd T hT) - f (intervalStart T hT))) :=
    f.continuous.sub ((continuous_subtype_val.div_const T).smul continuous_const)
  convert hc using 1
  funext t
  simp [correctedAngularLift, t.2]

private theorem correctedAngularLift_endpoints (T : ℝ) (hT : 0 < T) (f : C(Icc (0 : ℝ) T,V)) :
    correctedAngularLift T hT f 0 = correctedAngularLift T hT f T := by
  simp [correctedAngularLift, hT.le, hT.ne', intervalStart, intervalEnd]

private def closedAngularLoop (T : ℝ) (hT : 0 < T) (f : C(Icc (0 : ℝ) T,V)) : C(AddCircle T,V) := by
  let : Fact (0 < T) := ⟨hT⟩
  exact ⟨liftIco T 0 (correctedAngularLift T hT f),
    liftIco_zero_continuous (correctedAngularLift_endpoints T hT f)
      (correctedAngularLift_continuousOn T hT f)⟩

private theorem closedAngularLoop_eval (T : ℝ) (hT : 0 < T) (f : C(Icc (0 : ℝ) T,V))
    (t : Icc (0 : ℝ) T) :
    closedAngularLoop T hT f ((t.val : ℝ) : AddCircle T) =
      f t - (t.val/T) • (f (intervalEnd T hT) - f (intervalStart T hT)) := by
  let : Fact (0 < T) := ⟨hT⟩
  rcases t.2.2.eq_or_lt with ht | ht
  · have ht' : t = intervalEnd T hT := Subtype.ext ht
    rw [ht']
    change closedAngularLoop T hT f (T : AddCircle T) = _
    rw [AddCircle.coe_period]
    have h₀ : ((0 : ℝ) : AddCircle T) = 0 := rfl
    rw [← h₀]
    change liftIco T 0 (correctedAngularLift T hT f) ((0 : ℝ) : AddCircle T) = _
    rw [liftIco_zero_coe_apply (show (0 : ℝ) ∈ Ico 0 T from ⟨le_rfl,hT⟩)]
    simp [correctedAngularLift, intervalEnd, intervalStart, hT.le,hT.ne']
  · change liftIco T 0 (correctedAngularLift T hT f) ((t.val : ℝ) : AddCircle T) = _
    rw [liftIco_zero_coe_apply ⟨t.2.1,ht⟩]
    simp [correctedAngularLift, t.2]

private theorem exists_periodInterval_rep {T : ℝ} [Fact (0 < T)] (x : AddCircle T) :
    ∃ t : Icc (0 : ℝ) T, ((t.val : ℝ) : AddCircle T) = x := by
  let t := equivIco T 0 x
  have ht : t.val ∈ Ico (0 : ℝ) T := by simpa only [zero_add] using t.2
  exact ⟨⟨t.val, ht.1, ht.2.le⟩, coe_equivIco⟩

/-- A bounded linear map from one angular period in the uniform norm to
the periodic trace. It agrees with ordinary descent on endpoint-matched
data. The linear endpoint correction permits applying this map directly
to the actual finite spatial derivative traces of a family. -/
def periodicIntervalTrace (T : ℝ) (hT : 0 < T) : C(Icc (0 : ℝ) T,V) →L[ℝ] C(AddCircle T,V) := by
  let : Fact (0 < T) := ⟨hT⟩
  let L : C(Icc (0 : ℝ) T,V) →ₗ[ℝ] C(AddCircle T,V) :=
    { toFun := closedAngularLoop T hT
      map_add' := fun f g => by
        ext x
        obtain ⟨t,rfl⟩ := exists_periodInterval_rep x
        simp only [closedAngularLoop_eval T hT, ContinuousMap.add_apply, smul_add, smul_sub]
        abel
      map_smul' := fun a f => by
        ext x
        obtain ⟨t,rfl⟩ := exists_periodInterval_rep x
        simp [closedAngularLoop_eval T hT, ContinuousMap.smul_apply, smul_sub, smul_smul, mul_comm] }
  refine L.mkContinuous 3 (fun f => ?_)
  apply (ContinuousMap.norm_le_of_nonempty (L f)).mpr
  intro x
  obtain ⟨t,rfl⟩ := exists_periodInterval_rep x
  change ‖closedAngularLoop T hT f _‖ ≤ _
  rw [closedAngularLoop_eval T hT]
  have hRatio : ‖t.val/T‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (div_nonneg t.2.1 hT.le)]
    exact (div_le_one hT).2 t.2.2
  calc
    _ ≤ ‖f t‖ + ‖t.val/T‖ * (‖f (intervalEnd T hT)‖ + ‖f (intervalStart T hT)‖) :=
      (norm_sub_le _ _).trans (by rw [norm_smul]; gcongr; exact norm_sub_le _ _)
    _ ≤ ‖f‖ + 1 * (‖f‖ + ‖f‖) :=
      add_le_add (f.norm_coe_le_norm t)
        (mul_le_mul hRatio (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
          (by positivity) zero_le_one)
    _ = _ := by ring

theorem periodicIntervalTrace_apply_of_endpoints {T : ℝ} (hT : 0 < T) (f : C(Icc (0 : ℝ) T,V))
    (hf : f ⟨0, le_rfl, hT.le⟩ = f ⟨T, hT.le, le_rfl⟩) (t : Icc (0 : ℝ) T) :
    periodicIntervalTrace T hT f ((t.val : ℝ) : AddCircle T) = f t := by
  change closedAngularLoop T hT f _ = _
  rw [closedAngularLoop_eval T hT, show f (intervalEnd T hT) = f (intervalStart T hT) from hf.symm,
    sub_self, smul_zero, sub_zero]

end

end GarrenBoozer
