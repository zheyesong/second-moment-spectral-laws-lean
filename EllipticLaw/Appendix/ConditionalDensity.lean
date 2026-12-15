module

public import EllipticLaw.Appendix.RedrawConvergence
public import EllipticLaw.Model

/-! # Appendix A.5: a uniform upper density bound survives truncation -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

theorem conditional_inverse_mass_le_two {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) (hhalf : (1 : ℝ) / 2 ≤ μ.real E) :
    (μ E)⁻¹ ≤ (2 : ℝ≥0∞) := by
  have hq : 0 < μ.real E := by linarith
  have hpos : μ E ≠ 0 := by
    intro hz
    simp [Measure.real, hz] at hq
  apply (ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr hpos) (by finiteness)).mp
  have hreal : 1 / μ.real E ≤ 2 := (div_le_iff₀ hq).mpr (by linarith)
  simpa only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, Measure.real] using hreal

theorem boundedDensity_cond_twice {d : ℕ} (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (E : Set (Coordinates d)) (hE : MeasurableSet E) (hhalf : (1 : ℝ) / 2 ≤ μ.real E)
    (C : ℝ≥0) (hC : μ ≤ (C : ℝ≥0∞) • volume) :
    cond μ E ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) • volume := by
  intro T
  rw [cond_apply hE]
  have hc : μ (E ∩ T) ≤ (C : ℝ≥0∞) * volume T :=
    (measure_mono Set.inter_subset_right).trans (by
      simpa only [Measure.smul_apply, smul_eq_mul] using hC T)
  calc
    _ ≤ (μ E)⁻¹ * ((C : ℝ≥0∞) * volume T) := mul_le_mul_of_nonneg_left hc zero_le
    _ ≤ (2 : ℝ≥0∞) * ((C : ℝ≥0∞) * volume T) :=
      mul_le_mul_of_nonneg_right (conditional_inverse_mass_le_two μ E hhalf) zero_le
    _ = _ := by simp only [Measure.smul_apply, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]

end EllipticLaw
