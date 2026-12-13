import GarrenBoozer.NearAxis.RetainedOfRawGeometry
import GarrenBoozer.NearAxis.UniformAmplitude

namespace GarrenBoozer.NearAxis

open MvPolynomial Set Filter
open scoped Topology

set_option synthInstance.maxHeartbeats 60000 in
/-- Vanishing of the actual axis offsets and their toroidal derivatives
persists under both parameter variations. -/
theorem uniformAmplitude_diskJet_vanishesBelow_one {T : ℝ} [Fact (0 < T)]
    {s : Set ℝ} {δ₀ : ℝ} (hs : IsOpen s) (hδ₀ : δ₀ ∈ s)
    (Q : DiskJetData (uniformTraceFunctions (X := AddCircle T) δ₀))
    (hQ : ∀ δ ∈ s, ∀ φ : ℝ,
      (Q.map (parameterTraceEvaluation δ₀ δ (φ : AddCircle T))).VanishesBelow 1) :
    (Q.map (uniformParameterAmplitudeHom (X := AddCircle T) δ₀)).VanishesBelow 1 := by
  intro i
  constructor
  · intro a ha
    change (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) (Q.shape i)).coeff a = 0
    rw [coeff_map]
    apply uniformParameterAmplitudeHom_of_vanishing
    filter_upwards [hs.mem_nhds hδ₀] with δ hδ
    apply ContinuousMap.ext
    intro θ
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hz := (hQ δ hδ φ i).1 a ha
    change (MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : AddCircle T)) (Q.shape i)).coeff a = 0 at hz
    rw [coeff_map] at hz
    exact hz
  · intro a ha
    change (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) (Q.toroidal i)).coeff a = 0
    rw [coeff_map]
    apply uniformParameterAmplitudeHom_of_vanishing
    filter_upwards [hs.mem_nhds hδ₀] with δ hδ
    apply ContinuousMap.ext
    intro θ
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hz := (hQ δ hδ φ i).2 a ha
    change (MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : AddCircle T)) (Q.toroidal i)).coeff a = 0 at hz
    rw [coeff_map] at hz
    exact hz

end GarrenBoozer.NearAxis
