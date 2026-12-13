import GarrenBoozer.NearAxis.AxisDerivativeTraces
import GarrenBoozer.NearAxis.FrenetOffsetDerivatives
import GarrenBoozer.Foundations.CompactTraceChain

namespace GarrenBoozer.NearAxis

open Geometry Matrix Set

private theorem contDiff_vecDot (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : Vec3 ℝ × Vec3 ℝ => p.1 ⬝ᵥ p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  unfold dotProduct
  have hL := contDiffAt_pi.mp (contDiffAt_fst (𝕜 := ℝ) (n := n) (p := p))
  have hR := contDiffAt_pi.mp (contDiffAt_snd (𝕜 := ℝ) (n := n) (p := p))
  exact ContDiffAt.sum (fun i _ => (hL i).mul (hR i))

/-- Restriction, directional evaluation, and projection onto a moving
frame vector preserve the compact angular parameter trace. -/
theorem axisFrameDotTrace_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {n : ℕ} {X : ℝ → Vec3 ℝ → Vec3 ℝ}
    (hs : IsOpen s) (h : CompactSpatialDerivativeTraces K s n X) (k : ℕ) (hk : k ≤ n)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => X δ (T • basisPhi + z)) =ᶠ[nhds (transverseSlice t 0)] X δ)
    {F : ℝ → C(AddCircle T,Fin 3 → Vec3 ℝ)} (hF : ContDiffOn ℝ 2 F s)
    (i : Fin 3) (v : Fin k → Vec3 ℝ) :
    ∃ A : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 A s ∧
      ∀ δ ∈ s, ∀ t : ℝ, A δ (t : AddCircle T) =
        F δ (t : AddCircle T) i ⬝ᵥ iteratedFDeriv ℝ k (X δ) (transverseSlice t 0) v := by
  obtain ⟨D,hD,hDeq⟩ := axisDerivativeTrace_of_compactSpatialFamily h k hk hK hPer
  let L : (Vec3 ℝ [×k]→L[ℝ] Vec3 ℝ) →L[ℝ] Vec3 ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec3 ℝ) (Vec3 ℝ) v
  let E := compactTracePostcompose (K := AddCircle T) L
  let P := compactTracePostcompose (K := AddCircle T)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Vec3 ℝ) i)
  have hPair := ContDiffOn.compactTrace_prodMk (P.contDiff.comp_contDiffOn hF)
    (E.contDiff.comp_contDiffOn hD)
  obtain ⟨A,hA,hAeq⟩ := exists_contDiffOn_compactTrace_chain hs _ hPair
    (fun _ _ _ => (contDiff_vecDot 2).contDiffAt)
  refine ⟨A,hA,?_⟩
  intro δ hδ t
  rw [hAeq δ hδ, ContinuousMap.prod_eval]
  simp [P,E,L,hDeq δ hδ]

/-- Positive-order meridional derivatives of actual disk offsets
have two parameter derivatives in the uniform angular norm. -/
theorem offsetDerivativeTrace_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {n : ℕ} {X : ℝ → Vec3 ℝ → Vec3 ℝ}
    (hs : IsOpen s) (h : CompactSpatialDerivativeTraces K s n X) (k : ℕ) (hk : k ≤ n) (hk₀ : k ≠ 0)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => X δ (T • basisPhi + z)) =ᶠ[nhds (transverseSlice t 0)] X δ)
    (hSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ k (X δ) (transverseSlice t 0))
    (γ : ℝ → ℝ → Vec3 ℝ) (frame : ℝ → ℝ → Fin 3 → Vec3 ℝ)
    {F : ℝ → C(AddCircle T,Fin 3 → Vec3 ℝ)} (hF : ContDiffOn ℝ 2 F s)
    (hFeq : ∀ δ ∈ s, ∀ t : ℝ, F δ (t : AddCircle T) = frame δ t)
    (i : Fin 3) (v : Fin k → Transverse) :
    ∃ A : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 A s ∧
      ∀ δ ∈ s, ∀ t : ℝ, A δ (t : AddCircle T) =
        iteratedFDeriv ℝ k (meridionalOffsets (physicalFrameOffsets (X δ) (γ δ) (frame δ)) t i) 0 v := by
  obtain ⟨A,hA,hAeq⟩ := axisFrameDotTrace_of_compactFamily hs h k hk hK hPer hF i
    (fun j => transverseInclusion (v j))
  refine ⟨A,hA,?_⟩
  intro δ hδ t
  rw [hAeq δ hδ, hFeq δ hδ, physicalFrameOffsets_iteratedFDeriv _ _ _ _ _ hk₀ (hSlice δ hδ t)]

/-- A positive-order meridional derivative of the true toroidal offset
derivative uses the same trace tower, with one extra spatial order. -/
theorem offsetToroidalDerivativeTrace_of_compactFamily {T : ℝ} [Fact (0 < T)]
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {n : ℕ} {X : ℝ → Vec3 ℝ → Vec3 ℝ}
    (hs : IsOpen s) (h : CompactSpatialDerivativeTraces K s n X) (k : ℕ) (hk : k+1 ≤ n) (hk₀ : k ≠ 0)
    (hK : ∀ t ∈ Icc (0 : ℝ) T, transverseSlice t 0 ∈ K)
    (hPer : ∀ δ ∈ s, ∀ t : ℝ,
      (fun z => X δ (T • basisPhi + z)) =ᶠ[nhds (transverseSlice t 0)] X δ)
    (hSlice : ∀ δ ∈ s, ∀ t, ContDiffAt ℝ (k+1 : ℕ) (X δ) (transverseSlice t 0))
    (γ : ℝ → ℝ → Vec3 ℝ) (frame : ℝ → ℝ → Fin 3 → Vec3 ℝ)
    (hAxis : ∀ δ ∈ s, ∀ t, HasDerivAt (γ δ) (deriv (γ δ) t) t)
    {F F' : ℝ → C(AddCircle T,Fin 3 → Vec3 ℝ)}
    (hF : ContDiffOn ℝ 2 F s) (hF' : ContDiffOn ℝ 2 F' s)
    (hFeq : ∀ δ ∈ s, ∀ t : ℝ, F δ (t : AddCircle T) = frame δ t)
    (hFrame : ∀ δ ∈ s, ∀ t : ℝ, ∀ i, HasDerivAt (fun z => frame δ z i) (F' δ (t : AddCircle T) i) t)
    (i : Fin 3) (v : Fin k → Transverse) :
    ∃ A : ℝ → C(AddCircle T,ℝ), ContDiffOn ℝ 2 A s ∧
      ∀ δ ∈ s, ∀ t : ℝ, A δ (t : AddCircle T) =
        iteratedFDeriv ℝ k (meridionalOffsetsToroidal
          (physicalFrameOffsets (X δ) (γ δ) (frame δ)) t i) 0 v := by
  obtain ⟨A,hA,hAeq⟩ := axisFrameDotTrace_of_compactFamily hs h k ((Nat.le_succ k).trans hk)
    hK hPer hF' i (fun j => transverseInclusion (v j))
  obtain ⟨B,hB,hBeq⟩ := axisFrameDotTrace_of_compactFamily hs h (k+1) hk hK hPer hF i
    (Fin.snoc (fun j => transverseInclusion (v j)) basisPhi)
  refine ⟨fun δ => A δ + B δ,hA.add hB,?_⟩
  intro δ hδ t
  change A δ (t : AddCircle T) + B δ (t : AddCircle T) = _
  rw [hAeq δ hδ, hBeq δ hδ, hFeq δ hδ,
    physicalFrameOffsets_toroidal_iteratedFDeriv i k hk₀ (hSlice δ hδ t) (hAxis δ hδ t) (hFrame δ hδ t i)]

end GarrenBoozer.NearAxis
