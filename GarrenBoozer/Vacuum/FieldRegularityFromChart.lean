import GarrenBoozer.Vacuum.UngaugedProfiles
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Filter Topology

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

/-- The derivative of a parameter-preserving change of physical coordinates. -/
private noncomputable def parameterChartDerivative (e : Vec3 ℝ ≃L[ℝ] Vec3 ℝ) (a : Vec3 ℝ) :
    (ℝ × Vec3 ℝ) ≃L[ℝ] (ℝ × Vec3 ℝ) where
  toFun := fun p => (p.1,e p.2 + p.1 • a)
  invFun := fun p => (p.1,e.symm (p.2 - p.1 • a))
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  map_add' := by intro p q; simp [add_smul]; abel
  map_smul' := by intro c p; simp [smul_add,smul_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A finite vacuum covariant description gives joint `C²` regularity of
the actual physical field. The assumptions concern the given chart, its
spatial derivative, and the covector profile. A local inverse chart is
provided by the kernel-verified inverse function theorem. -/
theorem field_contDiffAt_of_covariant_chart
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {C : ℝ × Vec3 ℝ → Vec3 ℝ →L[ℝ] ℝ} {p : Vec3 ℝ}
    (hX : ContDiffAt ℝ 2 X (0,p))
    (hDX : ContDiffAt ℝ 2 (fun a : ℝ × Vec3 ℝ => fderiv ℝ (fun w => X (a.1,w)) a.2) (0,p))
    (hInv : (fderiv ℝ (fun w => X (0,w)) p).IsInvertible)
    (hC : ContDiffAt ℝ 2 C (0,p))
    (hCov : ∀ᶠ a in 𝓝 (0,p), ∀ v : Vec3 ℝ,
      B (a.1,X a) ⬝ᵥ fderiv ℝ (fun w => X (a.1,w)) a.2 v = C a v) :
    ContDiffAt ℝ 2 B (0,X (0,p)) := by
  let J := fun a : ℝ × Vec3 ℝ => fderiv ℝ (fun w => X (a.1,w)) a.2
  let z := ((0 : ℝ),p)
  let H : ℝ × Vec3 ℝ → ℝ × Vec3 ℝ := fun a => (a.1,X a)
  let chartField : ℝ × Vec3 ℝ → Vec3 ℝ := fun a i => C a ((J a).inverse (Pi.single i 1))
  have hMapInverse : ContDiffAt ℝ 2 (fun T : Vec3 ℝ →L[ℝ] Vec3 ℝ => T.inverse) (J z) :=
    hInv.contDiffAt_map_inverse
  have hJInv : ContDiffAt ℝ 2 (fun a => (J a).inverse) z := hMapInverse.comp z hDX
  have hSmooth : ContDiffAt ℝ 2 chartField z := by
    apply contDiffAt_pi.mpr
    intro i
    exact hC.clm_apply (hJInv.clm_apply contDiffAt_const)
  have hJnear : ∀ᶠ a in 𝓝 z, (J a).IsInvertible := by
    have hOpen := ContinuousLinearMap.isOpen_setOfPred_isInvertible
      (E := Vec3 ℝ) (F := Vec3 ℝ) (𝕜 := ℝ)
    exact hDX.continuousAt.eventually (hOpen.mem_nhds hInv)
  have hFieldEq : B ∘ H =ᶠ[𝓝 z] chartField := by
    filter_upwards [hCov,hJnear] with a hA hI
    ext i
    have he := congrArg (fun L : Vec3 ℝ →L[ℝ] Vec3 ℝ => L (Pi.single i 1)) hI.self_comp_inverse
    change J a ((J a).inverse (Pi.single i 1)) = Pi.single i 1 at he
    have hi := hA ((J a).inverse (Pi.single i 1))
    change B (a.1,X a) ⬝ᵥ J a ((J a).inverse (Pi.single i 1)) = _ at hi
    rw [he,dotProduct_single_one] at hi
    exact hi
  have hBH : ContDiffAt ℝ 2 (B ∘ H) z := hSmooth.congr_of_eventuallyEq hFieldEq
  have hH : ContDiffAt ℝ 2 H z := contDiff_fst.contDiffAt.prodMk hX
  let L := fderiv ℝ X z
  obtain ⟨e,he⟩ := hInv
  have he' : e.toContinuousLinearMap = J z := he
  let T := parameterChartDerivative e (L (1,0))
  have hSlice : HasFDerivAt (fun w : Vec3 ℝ => ((0 : ℝ),w))
      (ContinuousLinearMap.inr ℝ ℝ (Vec3 ℝ)) p :=
    (ContinuousLinearMap.inr ℝ ℝ (Vec3 ℝ)).hasFDerivAt
  have hXL := (hX.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  have hXJ := (hXL.comp p hSlice).fderiv
  change J z = L.comp (ContinuousLinearMap.inr ℝ ℝ (Vec3 ℝ)) at hXJ
  have hLinear : (ContinuousLinearMap.fst ℝ ℝ (Vec3 ℝ)).prod L = T.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro a
    change (a.1,L a) = (a.1,e a.2 + a.1 • L (1,0))
    congr 1
    have ha : a = ((0 : ℝ),a.2) + a.1 • ((1 : ℝ),(0 : Vec3 ℝ)) := by ext <;> simp
    conv_lhs => rw [ha]
    rw [map_add,map_smul]
    have hL : L (0,a.2) = e a.2 := by
      change (L.comp (ContinuousLinearMap.inr ℝ ℝ (Vec3 ℝ))) a.2 = e.toContinuousLinearMap a.2
      rw [← hXJ,he']
    exact congrArg (fun y => y + a.1 • L (1,0)) hL
  have hDer : HasFDerivAt H T.toContinuousLinearMap z := hLinear ▸
    (ContinuousLinearMap.fst ℝ ℝ (Vec3 ℝ)).hasFDerivAt.prodMk hXL
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let Hinv := hH.localInverse hDer hn
  have hHinv0 : Hinv (H z) = z := hH.localInverse_apply_image hDer hn
  have hHinv : ContDiffAt ℝ 2 Hinv (H z) := hH.to_localInverse hDer hn
  have hComp : ContDiffAt ℝ 2 ((B ∘ H) ∘ Hinv) (H z) := by
    have hAt : ContDiffAt ℝ 2 (B ∘ H) (Hinv (H z)) := by rw [hHinv0]; exact hBH
    exact hAt.comp _ hHinv
  have hRight := (hH.hasStrictFDerivAt hDer hn).eventually_right_inverse
  have hEq : B =ᶠ[𝓝 (H z)] (B ∘ H) ∘ Hinv := hRight.mono (fun a ha => (congrArg B ha).symm)
  exact hComp.congr_of_eventuallyEq hEq

/-- The ungauged radial flux term and toroidal term are sufficient to
recover regularity of the physical vacuum field on the common tube. -/
theorem field_contDiffAt_of_vacuumForm
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {ψ φ β G : ℝ × Vec3 ℝ → ℝ} {p : Vec3 ℝ}
    (hX : ContDiffAt ℝ 2 X (0,p))
    (hDX : ContDiffAt ℝ 2 (fun a : ℝ × Vec3 ℝ => fderiv ℝ (fun w => X (a.1,w)) a.2) (0,p))
    (hInv : (fderiv ℝ (fun w => X (0,w)) p).IsInvertible)
    (hψ : ContDiffAt ℝ 2 (fun a : ℝ × Vec3 ℝ => fderiv ℝ (fun w => ψ (a.1,w)) a.2) (0,p))
    (hφ : ContDiffAt ℝ 2 (fun a : ℝ × Vec3 ℝ => fderiv ℝ (fun w => φ (a.1,w)) a.2) (0,p))
    (hβ : ContDiffAt ℝ 2 β (0,p)) (hG : ContDiffAt ℝ 2 G (0,p))
    (hCov : ∀ᶠ a in 𝓝 (0,p), ∀ v : Vec3 ℝ,
      B (a.1,X a) ⬝ᵥ fderiv ℝ (fun w => X (a.1,w)) a.2 v =
        β a * fderiv ℝ (fun w => ψ (a.1,w)) a.2 v + G a * fderiv ℝ (fun w => φ (a.1,w)) a.2 v) :
    ContDiffAt ℝ 2 B (0,X (0,p)) := by
  let C : ℝ × Vec3 ℝ → Vec3 ℝ →L[ℝ] ℝ := fun a =>
    β a • fderiv ℝ (fun w => ψ (a.1,w)) a.2 + G a • fderiv ℝ (fun w => φ (a.1,w)) a.2
  have hC : ContDiffAt ℝ 2 C (0,p) := (hβ.smul hψ).add (hG.smul hφ)
  exact field_contDiffAt_of_covariant_chart hX hDX hInv hC hCov

/-- The finite regularity of the actual ungauged flux profile and its
reference angular shift supplies the jointly `C²` physical field. -/
theorem field_contDiffAt_of_shifted_fluxVacuumForm
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {p : Vec3 ℝ} {θ : Vec3 ℝ → ℝ}
    {β : ℝ × Transverse → ℝ} {G scale : ℝ → ℝ} {shift fluxShape : Transverse → ℝ}
    (hX : ContDiffAt ℝ 2 X (0,p))
    (hDX : ContDiffAt ℝ 2 (fun a : ℝ × Vec3 ℝ => fderiv ℝ (fun w => X (a.1,w)) a.2) (0,p))
    (hInv : (fderiv ℝ (fun w => X (0,w)) p).IsInvertible)
    (hβ : ContDiffAt ℝ 2 β (0,referenceDiskProjection p))
    (hG : ContDiffAt ℝ 2 G 0) (hScale : ContDiffAt ℝ 2 scale 0)
    (hShift : ContDiffAt ℝ 3 shift (referenceDiskProjection p))
    (hFlux : ContDiffAt ℝ 3 fluxShape (referenceDiskProjection p))
    (hCov : ∀ᶠ a in 𝓝 (0,p), ∀ v : Vec3 ℝ,
      B (a.1,X a) ⬝ᵥ fderiv ℝ (fun w => X (a.1,w)) a.2 v =
        boozerOneForm (fun w => scale a.1 * fluxShape (referenceDiskProjection w))
          θ (shiftedToroidalLabel shift) (fun w => β (a.1,referenceDiskProjection w))
          (fun _ => 0) (fun _ => G a.1) a.2 v) :
    ContDiffAt ℝ 2 B (0,X (0,p)) := by
  let ψ := fun a : ℝ × Vec3 ℝ => scale a.1 * fluxShape (referenceDiskProjection a.2)
  let φ := fun a : ℝ × Vec3 ℝ => shiftedToroidalLabel shift a.2
  let β' := fun a : ℝ × Vec3 ℝ => β (a.1,referenceDiskProjection a.2)
  let G' := fun a : ℝ × Vec3 ℝ => G a.1
  have hβ' : ContDiffAt ℝ 2 β' (0,p) := hβ.comp (0,p)
    (contDiff_fst.contDiffAt.prodMk (referenceDiskProjection.contDiff.comp contDiff_snd).contDiffAt)
  have hG' : ContDiffAt ℝ 2 G' (0,p) := hG.comp (0,p) contDiff_fst.contDiffAt
  have hφ' : ContDiffAt ℝ 3 (shiftedToroidalLabel shift) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.add
      (hShift.comp p referenceDiskProjection.contDiff.contDiffAt)
  have hφd : ContDiffAt ℝ 2 (fun a : ℝ × Vec3 ℝ => fderiv ℝ (fun w => φ (a.1,w)) a.2) (0,p) :=
    (hφ'.fderiv_right (by norm_num : (2 : WithTop ℕ∞)+1 ≤ 3)).comp (0,p) contDiff_snd.contDiffAt
  let σ : Vec3 ℝ → ℝ := fluxShape ∘ referenceDiskProjection
  have hσ : ContDiffAt ℝ 3 σ p := hFlux.comp p referenceDiskProjection.contDiff.contDiffAt
  have hScale' : ContDiffAt ℝ 2 (fun a : ℝ × Vec3 ℝ => scale a.1) (0,p) :=
    hScale.comp (0,p) contDiff_fst.contDiffAt
  have hσd : ContDiffAt ℝ 2 (fun a : ℝ × Vec3 ℝ => fderiv ℝ σ a.2) (0,p) :=
    (hσ.fderiv_right (by norm_num : (2 : WithTop ℕ∞)+1 ≤ 3)).comp (0,p) contDiff_snd.contDiffAt
  have hψd : ContDiffAt ℝ 2 (fun a : ℝ × Vec3 ℝ => fderiv ℝ (fun w => ψ (a.1,w)) a.2) (0,p) := by
    apply (hScale'.smul hσd).congr_of_eventuallyEq
    have hProjection : ContinuousAt (fun a : ℝ × Vec3 ℝ => a.2) (0,p) :=
      continuous_snd.continuousAt
    filter_upwards [hProjection.tendsto.eventually (hσ.eventually (by norm_num))] with a ha
    have hd := ((ha.differentiableAt (by norm_num)).hasFDerivAt.const_mul (scale a.1)).fderiv
    exact hd
  apply field_contDiffAt_of_vacuumForm hX hDX hInv hψd hφd hβ' hG'
  filter_upwards [hCov] with a ha v
  simpa only [boozerOneForm,zero_mul,zero_add,add_comm,ψ,φ,β',G'] using ha v

end GarrenBoozer.Vacuum
