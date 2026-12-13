import GarrenBoozer.NearAxis.ActualFrenetFrame
import GarrenBoozer.Vacuum.PeriodicTraceRegularity

namespace GarrenBoozer.NearAxis

open Geometry Filter Set
open scoped Topology

noncomputable section

/-- An actual spatially C² radial covariant coefficient on the common
disk tube gives its trace on the circle and the trace of its angular
derivative. The trace is C² in the transverse variables in the
uniform norm on the circle. -/
theorem betaDiskTraces_of_local_C2 {T : ℝ} [Fact (0 < T)] {s : Set Transverse}
    {β : Vec3 ℝ → ℝ} (hs : IsOpen s)
    (hβ : ∀ u ∈ s, ∀ t, ContDiffAt ℝ 2 β (transverseSlice t u))
    (hPer : ∀ u ∈ s, Function.Periodic (fun t => β (transverseSlice t u)) T) :
    ∃ B D : Transverse → C(AddCircle T, ℂ), ContDiffOn ℝ 2 B s ∧
      (∀ u ∈ s, ∀ t : ℝ, B u (t : AddCircle T) = (β (transverseSlice t u) : ℂ)) ∧
      (∀ u ∈ s, ∀ t : ℝ,
        D u (t : AddCircle T) = (fderiv ℝ β (transverseSlice t u) basisPhi : ℂ)) := by
  classical
  let F : Transverse × ℝ → ℂ := fun p => β (transverseSlice p.2 p.1)
  let G : Transverse → ℝ → ℂ := fun u t => (fderiv ℝ β (transverseSlice t u) basisPhi : ℂ)
  let L : Transverse × ℝ →L[ℝ] Vec3 ℝ :=
    transverseInclusion.comp (ContinuousLinearMap.fst ℝ Transverse ℝ) +
      (ContinuousLinearMap.snd ℝ Transverse ℝ).smulRight basisPhi
  have hF : ContDiffOn ℝ 2 F (s ×ˢ (univ : Set ℝ)) := by
    intro p hp
    have h := (hβ p.1 hp.1 p.2).comp p L.contDiff.contDiffAt
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p h).contDiffWithinAt
  have hDer (u : s) (t : ℝ) :
      HasDerivAt (fun v : ℝ => F (u,v)) (G u t) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (((hβ u u.2 t).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_toroidalSliceLine t u))
  have hValue (u : s) : ∃ A : C(AddCircle T, ℂ), ∀ t : ℝ, A (t : AddCircle T) = F (u,t) :=
    Vacuum.continuousTrace_of_periodic (Fact.out : 0 < T)
      (continuous_iff_continuousAt.mpr (fun t => (hDer u t).continuousAt))
      (fun t => congrArg Complex.ofReal (hPer u u.2 t))
  have hAngular (u : s) : ∃ A : C(AddCircle T, ℂ), ∀ t : ℝ, A (t : AddCircle T) = G u t := by
    apply Vacuum.continuousTrace_of_periodic (Fact.out : 0 < T)
    · apply continuous_iff_continuousAt.mpr
      intro t
      have hD : ContinuousAt (fun a => fderiv ℝ β a basisPhi) (transverseSlice t u) :=
        ((hβ u u.2 t).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
      have hc : ContinuousAt ((fun a : Vec3 ℝ => fderiv ℝ β a basisPhi) ∘
          fun v : ℝ => transverseSlice v u) t :=
        ContinuousAt.comp (f := fun v : ℝ => transverseSlice v u) hD
          (hasDerivAt_toroidalSliceLine t u).continuousAt
      exact Complex.continuous_ofReal.continuousAt.comp hc
    · intro t
      have hp : HasDerivAt (fun v : ℝ => v+T) 1 t := by
        simpa only [id_eq] using (hasDerivAt_id t).add_const T
      have hShift : HasDerivAt (fun v : ℝ => F (u,v+T)) (G u (t+T)) t := by
        simpa only [one_smul, Function.comp_def] using (hDer u (t+T)).scomp t hp
      have he : (fun v : ℝ => F (u,v+T)) = fun v : ℝ => F (u,v) :=
        funext (fun v => congrArg Complex.ofReal (hPer u u.2 v))
      rw [he] at hShift
      exact hShift.unique (hDer u t)
  choose trace hTrace using hValue
  choose angular hAngularTrace using hAngular
  let B : Transverse → C(AddCircle T, ℂ) := fun u => if hu : u ∈ s then trace ⟨u,hu⟩ else 0
  let D : Transverse → C(AddCircle T, ℂ) := fun u => if hu : u ∈ s then angular ⟨u,hu⟩ else 0
  have hB (u : Transverse) (hu : u ∈ s) (t : ℝ) : B u (t : AddCircle T) = F (u,t) := by
    simpa only [B, dite_eq_left hu] using hTrace ⟨u,hu⟩ t
  have hD (u : Transverse) (hu : u ∈ s) (t : ℝ) : D u (t : AddCircle T) = G u t := by
    simpa only [D, dite_eq_left hu] using hAngularTrace ⟨u,hu⟩ t
  exact ⟨B,D,Vacuum.contDiffOn_periodicTrace hs hF hB,hB,hD⟩

end

end GarrenBoozer.NearAxis
