module

public import EllipticLaw.Section4.NormalizedComplexLaw

/-! # Nonatomic square-integrable planar laws have positive variance -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem complex_boundedDensity_noAtoms (μ : Measure ℂ) {D : ℝ≥0∞}
    (hD : μ ≤ D • (volume : Measure ℂ)) : NullSingletonClass μ := by
  refine ⟨fun z => ?_⟩
  apply le_antisymm _ bot_le
  have hh := hD {z}
  change μ {z} ≤ (0 : ℝ≥0∞)
  simpa only [Measure.smul_apply, smul_eq_mul, measure_singleton, mul_zero] using! hh

theorem complexVariance_pos (μ : Measure ℂ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : MemLp (fun z : ℂ => z) 2 μ) : 0 < complexVariance μ := by
  have hi : Integrable (fun z : ℂ => ‖z - complexMean μ‖ ^ 2) μ :=
    memLp_norm_square_integrable (hμ.sub (memLp_const (complexMean μ)))
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi).mpr
  have hs : Function.support (fun z : ℂ => ‖z - complexMean μ‖ ^ 2) = {complexMean μ}ᶜ := by
    ext z
    simp [Function.support, sub_eq_zero]
  rw [hs, measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_singleton, measure_univ]
  norm_num

end EllipticLaw.Section4
