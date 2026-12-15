module

public import EllipticLaw.Section4.LargeCoefficientRowConcentration
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Concentration and planar density under scalar changes of scale -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem scaled_complex_disk_probability (μ : Measure ℂ) {c : ℂ} (hc : c ≠ 0) (w : ℂ) (r : ℝ) :
    (μ.map (fun z => c * z)).real {z | ‖z - w‖ ≤ r} = μ.real {z | ‖z - w / c‖ ≤ r / ‖c‖} := by
  rw [map_measureReal_apply (by fun_prop) (show MeasurableSet {z : ℂ | ‖z - w‖ ≤ r} by measurability)]
  change μ.real {z | ‖c * z - w‖ ≤ r} = _
  rw [complex_weighted_disk_preimage hc]

theorem concentrationFunction_map_mul_const (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {c : ℂ} (hc : c ≠ 0) (r : ℝ) :
    concentrationFunction (μ.map (fun z => c * z)) r = concentrationFunction μ (r / ‖c‖) := by
  letI : IsProbabilityMeasure (μ.map (fun z => c * z)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply le_antisymm
  · apply ciSup_le
    intro w
    rw [scaled_complex_disk_probability μ hc]
    exact probability_le_concentrationFunction μ _ _
  · apply ciSup_le
    intro w
    have hh := probability_le_concentrationFunction (μ.map (fun z => c * z)) r (c * w)
    rw [scaled_complex_disk_probability μ hc, mul_div_cancel_left₀ w hc] at hh
    exact hh

theorem map_complex_volume_real_mul {s : ℝ} (hs : s ≠ 0) :
    (volume : Measure ℂ).map (fun z => (s : ℂ) * z) =
      ENNReal.ofReal (|s ^ 2|⁻¹) • (volume : Measure ℂ) := by
  have hh := Measure.map_addHaar_smul (volume : Measure ℂ) hs
  simpa only [Complex.finrank_real_complex, Complex.real_smul, Complex.ofReal_mul,
    abs_inv] using hh

theorem real_scaled_complex_density_bound (μ : Measure ℂ) {D : ℝ≥0∞}
    (hD : μ ≤ D • (volume : Measure ℂ)) {s : ℝ} (hs : s ≠ 0) :
    μ.map (fun z => (s : ℂ) * z) ≤
      (D * ENNReal.ofReal (|s ^ 2|⁻¹)) • (volume : Measure ℂ) := by
  have hh := Measure.map_mono hD (by fun_prop : Measurable (fun z : ℂ => (s : ℂ) * z))
  rw [Measure.map_smul _ (by fun_prop), map_complex_volume_real_mul hs, smul_smul] at hh
  exact hh

end EllipticLaw.Section4
