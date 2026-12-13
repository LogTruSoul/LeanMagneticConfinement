import GarrenBoozer.NearAxis.DiskDerivativeTaylor

namespace GarrenBoozer.NearAxis

open Geometry Set Filter
open scoped Topology

/-- Periodicity on an open disk tube gives an equality of spatial
germs at every point of its axis. This permits differentiating
the equality transversely as well as toroidally. -/
theorem periodicDiskGerm_of_periodicTube {E : Type*} {f : Vec3 ℝ → E}
    {D : Set Transverse} (hD : D ∈ 𝓝 (0 : Transverse)) {T : ℝ}
    (hper : ∀ w ∈ D, Function.Periodic (fun φ => f (transverseSlice φ w)) T)
    (φ : ℝ) :
    (fun z => f (T • basisPhi + z)) =ᶠ[𝓝 (transverseSlice φ 0)] f := by
  let project (z : Vec3 ℝ) : Transverse := ![z 0,z 1]
  have hc : Continuous project := by
    apply continuous_pi
    intro i
    fin_cases i <;> exact continuous_apply _
  have hp : project (transverseSlice φ 0) = 0 := by
    ext i
    fin_cases i <;> simp [project,transverseSlice_coordinates]
  have hn : ∀ᶠ z in 𝓝 (transverseSlice φ 0), project z ∈ D :=
    hc.continuousAt.tendsto.eventually (hp.symm ▸ hD)
  filter_upwards [hn] with z hz
  let w := project z
  have hSch : transverseSlice (z 2) w = z := by
    ext i
    fin_cases i <;> simp [w,project,transverseSlice_coordinates]
  have hMove : T • basisPhi + transverseSlice (z 2) w = transverseSlice (z 2+T) w := by
    simp only [transverseSlice,add_smul]
    ac_rfl
  calc
    f (T • basisPhi + z) = f (transverseSlice (z 2+T) w) := by rw [← hMove,hSch]
    _ = f (transverseSlice (z 2) w) := hper w hz (z 2)
    _ = f z := congrArg f hSch

end GarrenBoozer.NearAxis
