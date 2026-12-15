module

public import EllipticLaw.Section4.DiniEnvelope

/-! # Translation preserves the concentration function and Dini envelope -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem translated_disk_probability (μ : Measure ℂ) (a w : ℂ) (r : ℝ) :
    (μ.map (fun z => a + z)).real {z | ‖z - w‖ ≤ r} = μ.real {z | ‖z - (w - a)‖ ≤ r} := by
  rw [map_measureReal_apply (by fun_prop) (show MeasurableSet {z : ℂ | ‖z - w‖ ≤ r} by measurability)]
  congr 1
  ext z
  change (‖a + z - w‖ ≤ r) ↔ (‖z - (w - a)‖ ≤ r)
  have he : a + z - w = z - (w - a) := by ring
  rw [he]

theorem concentrationFunction_map_add_const (μ : Measure ℂ) [IsProbabilityMeasure μ] (a : ℂ) (r : ℝ) :
    concentrationFunction (μ.map (fun z => a + z)) r = concentrationFunction μ r := by
  letI : IsProbabilityMeasure (μ.map (fun z => a + z)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply le_antisymm
  · apply ciSup_le
    intro w
    rw [translated_disk_probability]
    exact probability_le_concentrationFunction μ r _
  · apply ciSup_le
    intro w
    have hh := probability_le_concentrationFunction (μ.map (fun z => a + z)) r (a + w)
    rw [translated_disk_probability] at hh
    simpa only [add_sub_cancel_left] using hh

theorem diniEnvelope_map_add_const (μ : Measure ℂ) [IsProbabilityMeasure μ] (a : ℂ) (δ : ℝ) :
    diniEnvelope (μ.map (fun z => a + z)) δ = diniEnvelope μ δ := by
  unfold diniEnvelope
  simp_rw [concentrationFunction_map_add_const]

theorem hasDiniSmallBall_map_add_const (μ : Measure ℂ) [IsProbabilityMeasure μ] (a : ℂ)
    (hD : HasDiniSmallBall μ) : HasDiniSmallBall (μ.map (fun z => a + z)) := by
  unfold HasDiniSmallBall at hD ⊢
  simp_rw [concentrationFunction_map_add_const]
  exact hD

end EllipticLaw.Section4
