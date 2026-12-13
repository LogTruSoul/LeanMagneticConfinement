import GarrenBoozer.Vacuum.PeriodicVacuumTraces
import GarrenBoozer.Foundations.CompactTrace

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open AddCircle

private theorem continuousOn_joint_circleTrace {E V : Type*} [TopologicalSpace E]
    [TopologicalSpace V] {T : ℝ} {s : Set E} {F : E × ℝ → V} {A : E → C(AddCircle T,V)}
    (hF : ContinuousOn F (s ×ˢ univ))
    (hA : ∀ w ∈ s, ∀ t : ℝ, A w (t : AddCircle T) = F (w,t)) :
    ContinuousOn (Function.uncurry (fun w k => A w k)) (s ×ˢ univ) := by
  let f : s × AddCircle T → V := fun p => A p.1 p.2
  have hQ : IsOpenQuotientMap ((↑) : ℝ → AddCircle T) := QuotientAddGroup.isOpenQuotientMap_mk
  have hProd : IsOpenQuotientMap (fun p : s × ℝ => (p.1,(p.2 : AddCircle T))) :=
    IsOpenQuotientMap.id.prodMap hQ
  have hFC : Continuous (fun p : s × ℝ => F (p.1,p.2)) := by
    have hc : Continuous (fun p : s × ℝ => ((p.1 : E),p.2)) := by fun_prop
    exact hF.comp_continuous hc (fun p => ⟨p.1.2,mem_univ _⟩)
  have hf : Continuous f := hProd.continuous_comp_iff.mp (by
    change Continuous (fun p : s × ℝ => A p.1 (p.2 : AddCircle T))
    rw [show (fun p : s × ℝ => A p.1 (p.2 : AddCircle T)) = fun p => F (p.1,p.2) from
      funext (fun p => hA p.1 p.1.2 p.2)]
    exact hFC)
  apply continuousOn_iff_continuous_domRestrict.mpr
  let Q : ↥(s ×ˢ (univ : Set (AddCircle T))) → s × AddCircle T := fun p =>
    (⟨p.1.1,p.2.1⟩,p.1.2)
  have hQ' : Continuous Q := by
    exact (continuous_fst.comp continuous_subtype_val).subtype_mk (fun p => p.2.1) |>.prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact hf.comp hQ'

/-- Joint finite regularity of a real angular lift gives uniform-norm
regularity of its periodic traces in the meridional parameters. The proof
uses the open quotient onto the circle and compact trace differentiation. -/
theorem contDiffOn_periodicTrace {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℝ} [Fact (0 < T)]
    {s : Set E} (hs : IsOpen s) {n : ℕ} {F : E × ℝ → V} {A : E → C(AddCircle T,V)}
    (hF : ContDiffOn ℝ n F (s ×ˢ univ))
    (hA : ∀ w ∈ s, ∀ t : ℝ, A w (t : AddCircle T) = F (w,t)) : ContDiffOn ℝ n A s := by
  induction n generalizing V with
  | zero =>
    exact contDiffOn_zero.mpr (ContinuousMap.continuousOn_of_continuousOn_uncurry A
      (continuousOn_joint_circleTrace hF.continuousOn hA))
  | succ n ih =>
    let I := ContinuousLinearMap.inl ℝ E ℝ
    let FD : E × ℝ → E →L[ℝ] V := fun p => (fderiv ℝ F p).comp I
    have hOpen : IsOpen (s ×ˢ (univ : Set ℝ)) := hs.prod isOpen_univ
    have hFD : ContDiffOn ℝ n FD (s ×ˢ univ) := by
      have hDer := hF.fderiv_of_isOpen hOpen (show (n : WithTop ℕ∞) + 1 ≤ (n.succ : ℕ) from by
        push_cast; rfl)
      exact hDer.clm_comp contDiffOn_const
    have hD (w : E) (hw : w ∈ s) (t : ℝ) : HasFDerivAt (fun u => F (u,t)) (FD (w,t)) w := by
      have hMem : (w,t) ∈ s ×ˢ (univ : Set ℝ) := ⟨hw,mem_univ t⟩
      have hDiff := (hF.contDiffAt (hOpen.mem_nhds hMem)).differentiableAt
        (show ((n.succ : ℕ) : WithTop ℕ∞) ≠ 0 from by positivity)
      have hSlice : HasFDerivAt (fun u : E => (u,t)) I w := by
        have he : (fun u : E => (u,t)) = fun u => I u + (0,t) := by
          funext u
          simp [I]
        rw [he]
        exact I.hasFDerivAt.add_const ((0 : E),t)
      exact hDiff.hasFDerivAt.comp w hSlice
    have hPeriod (w : E) (hw : w ∈ s) : Function.Periodic (fun t => FD (w,t)) T := by
      intro t
      have hEq : (fun u => F (u,t+T)) =ᶠ[𝓝 w] fun u => F (u,t) := by
        filter_upwards [hs.mem_nhds hw] with u hu
        rw [← hA u hu (t+T), ← hA u hu t,AddCircle.coe_add_period]
      exact ((hD w hw (t+T)).congr_of_eventuallyEq hEq.symm).unique (hD w hw t)
    have hEx (w : s) : ∃ d : C(AddCircle T,E →L[ℝ] V),
        ∀ t : ℝ, d (t : AddCircle T) = FD (w,t) := by
      apply continuousTrace_of_periodic (Fact.out : 0 < T) _ (hPeriod w w.2)
      exact hFD.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨w.2,mem_univ _⟩)
    classical
    choose traceDeriv hTrace using hEx
    let D : E → C(AddCircle T,E →L[ℝ] V) := fun w => if hw : w ∈ s then traceDeriv ⟨w,hw⟩ else 0
    have hLift (w : E) (hw : w ∈ s) (t : ℝ) : D w (t : AddCircle T) = FD (w,t) := by
      simpa only [D,dite_eq_left hw] using hTrace ⟨w,hw⟩ t
    have hReg : ContDiffOn ℝ n D s := ih hFD hLift
    have hPoint (w : E) (hw : w ∈ s) (t : AddCircle T) :
        HasFDerivAt (fun u => A u t) (D w t) w := by
      obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [hLift w hw t]
      apply (hD w hw t).congr_of_eventuallyEq
      exact (show ∀ᶠ u in 𝓝 w, u ∈ s from hs.mem_nhds hw).mono (fun u hu => hA u hu t)
    simpa only [Nat.cast_succ] using contDiffOn_compactTrace_succ hs hReg hPoint

end GarrenBoozer.Vacuum
