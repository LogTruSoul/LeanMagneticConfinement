import GarrenBoozer.Foundations.CompactTrace
import GarrenBoozer.Foundations.CompactSpatialVariations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace GarrenBoozer

open Filter Set
open scoped Topology

noncomputable section

universe u

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
variable {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Combining two angular traces preserves parameter regularity in the uniform norm. -/
theorem ContDiffOn.compactTrace_prodMk {s : Set ℝ} {n : WithTop ℕ∞}
    {f : ℝ → C(K,V)} {g : ℝ → C(K,W)}
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s) :
    ContDiffOn ℝ n (fun t => (f t).prodMk (g t)) s := by
  let L := compactTracePostcompose (K := K) (ContinuousLinearMap.inl ℝ V W)
  let R := compactTracePostcompose (K := K) (ContinuousLinearMap.inr ℝ V W)
  have h := (L.contDiff.comp_contDiffOn hf).add (R.contDiff.comp_contDiffOn hg)
  have he : (fun t => L (f t) + R (g t)) = fun t => (f t).prodMk (g t) := by
    funext t
    ext k <;> simp [L, R, ContinuousMap.prodMk]
  exact he ▸ h

private def traceApply (A : C(K,V →L[ℝ] W)) (v : C(K,V)) : C(K,W) :=
  ⟨fun k => A k (v k), A.continuous.clm_apply v.continuous⟩

private theorem isBoundedBilinearMap_traceApply :
    IsBoundedBilinearMap ℝ (fun p : C(K,V →L[ℝ] W) × C(K,V) => traceApply p.1 p.2) where
  add_left := fun _ _ _ => ContinuousMap.ext (fun _ => rfl)
  smul_left := fun _ _ _ => ContinuousMap.ext (fun _ => rfl)
  add_right := fun a b c => ContinuousMap.ext (fun k => map_add (a k) (b k) (c k))
  smul_right := fun r a b => ContinuousMap.ext (fun k => map_smul (a k) r (b k))
  bound := ⟨1, by norm_num, fun a b => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro k
    exact ((a k).le_opNorm (b k)).trans
      (mul_le_mul (a.norm_coe_le_norm k) (b.norm_coe_le_norm k) (norm_nonneg (b k)) (norm_nonneg a))⟩

/-- Postcomposition by a finite-regularity map preserves the same
parameter regularity in the uniform norm on a compact angular domain.
The target map only needs to be regular at values of the actual trace. -/
theorem contDiffOn_compactTrace_chain {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ → C(K,V)} {g : V → W} {A : ℝ → C(K,W)} {n : ℕ}
    (hf : ContDiffOn ℝ n f s)
    (hg : ∀ t ∈ s, ∀ k, ContDiffAt ℝ n g (f t k))
    (hA : ∀ t ∈ s, ∀ k, A t k = g (f t k)) :
    ContDiffOn ℝ n A s := by
  induction n generalizing W with
  | zero =>
    apply contDiffOn_zero.mpr
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry A
    have hFst : MapsTo Prod.fst (s ×ˢ (univ : Set K)) s := fun _ hp => hp.1
    have hCont : ContinuousOn (f ∘ Prod.fst) (s ×ˢ (univ : Set K)) :=
      hf.continuousOn.comp continuous_fst.continuousOn hFst
    have hPair : ContinuousOn (fun p : ℝ × K => (f p.1,p.2)) (s ×ˢ univ) :=
      hCont.prodMk continuous_snd.continuousOn
    have he : ContinuousOn (fun p : ℝ × K => f p.1 p.2) (s ×ˢ univ) :=
      continuous_eval.comp_continuousOn hPair
    have hc : ContinuousOn (fun p : ℝ × K => g (f p.1 p.2)) (s ×ˢ univ) := fun p hp =>
      ContinuousAt.comp_continuousWithinAt (f := fun q : ℝ × K => f q.1 q.2)
        (hg p.1 hp.1 p.2).continuousAt (he p hp)
    exact hc.congr (fun p hp => hA p.1 hp.1 p.2)
  | succ n ih =>
    classical
    have hG (t : ℝ) (ht : t ∈ s) (k : K) : ContDiffAt ℝ n (fderiv ℝ g) (f t k) :=
      (hg t ht k).fderiv_right (by push_cast; rfl)
    let GD : ℝ → C(K,V →L[ℝ] W) := fun t => if ht : t ∈ s then
      ⟨fun k => fderiv ℝ g (f t k), continuous_iff_continuousAt.2
        (fun k => (hG t ht k).continuousAt.comp ((f t).continuous.continuousAt))⟩ else 0
    have hGD (t : ℝ) (ht : t ∈ s) (k : K) : GD t k = fderiv ℝ g (f t k) := by
      simp [GD, ht]
    have hC : ContDiffOn ℝ n GD s := ih (hf.of_le (by exact_mod_cast Nat.le_succ n)) hG hGD
    have hD : ContDiffOn ℝ n (deriv f) s := hf.deriv_of_isOpen hs (by push_cast; rfl)
    have hR : ContDiffOn ℝ n (fun t => traceApply (GD t) (deriv f t)) s :=
      (isBoundedBilinearMap_traceApply (K := K) (V := V) (W := W)).contDiff.comp₂_contDiffOn hC hD
    let U : W →L[ℝ] ℝ →L[ℝ] W :=
      ContinuousLinearMap.smulRightL ℝ ℝ W (ContinuousLinearMap.id ℝ ℝ)
    let D : ℝ → C(K,ℝ →L[ℝ] W) := fun t => compactTracePostcompose U (traceApply (GD t) (deriv f t))
    have hR' : ContDiffOn ℝ n D s :=
      (compactTracePostcompose (K := K) U).contDiff.comp_contDiffOn hR
    have hPoint (t : ℝ) (ht : t ∈ s) (k : K) :
        HasFDerivAt (fun u => A u k) (D t k) t := by
      have hfp := ((hf.contDiffAt (hs.mem_nhds ht)).differentiableAt (by positivity)).hasDerivAt
      let E : C(K,V) →L[ℝ] V := ContinuousMap.evalCLM ℝ k
      have he : HasDerivAt (E ∘ f) (E (deriv f t)) t :=
        E.hasFDerivAt.comp_hasDerivAt t hfp
      have hgp := ((hg t ht k).differentiableAt (by positivity)).hasFDerivAt.comp_hasDerivAt t he
      have hEq : (fun u => A u k) =ᶠ[𝓝 t] (fun u => g (f u k)) :=
        (show ∀ᶠ u in 𝓝 t, u ∈ s from hs.mem_nhds ht).mono (fun u hu => hA u hu k)
      rw [show D t k = (ContinuousLinearMap.id ℝ ℝ).smulRight
          (fderiv ℝ g (f t k) (deriv f t k)) by simp [D, U, traceApply, hGD t ht]]
      exact (hgp.congr_of_eventuallyEq hEq).hasFDerivAt
    have hDone := contDiffOn_compactTrace_succ hs hR' hPoint
    simpa only [Nat.cast_succ] using hDone

/-- Construct the compact trace of a pointwise composition on the parameter region. -/
theorem exists_contDiffOn_compactTrace_chain {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ → C(K,V)} (g : V → W) {n : ℕ}
    (hf : ContDiffOn ℝ n f s) (hg : ∀ t ∈ s, ∀ k, ContDiffAt ℝ n g (f t k)) :
    ∃ A : ℝ → C(K,W), ContDiffOn ℝ n A s ∧ ∀ t ∈ s, ∀ k, A t k = g (f t k) := by
  classical
  let A : ℝ → C(K,W) := fun t => if ht : t ∈ s then
    ⟨fun k => g (f t k), continuous_iff_continuousAt.mpr
      (fun k => (hg t ht k).continuousAt.comp ((f t).continuous.continuousAt))⟩ else 0
  have hA (t : ℝ) (ht : t ∈ s) (k : K) : A t k = g (f t k) := by simp [A, ht]
  exact ⟨A, contDiffOn_compactTrace_chain hs hf hg hA, hA⟩

end

end GarrenBoozer
