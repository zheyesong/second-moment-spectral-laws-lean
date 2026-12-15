module

public import EllipticLaw.Appendix.SemicircleSquareLaw

/-! # An explicit semicircle comparison measure

The measure is the equally weighted mixture of the two signed square roots of
Beta(1/2,3/2), scaled by twice the square root of the variance parameter.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def semicircleScale (b : ℝ) : ℝ := 2 * Real.sqrt b

def semicircleMeasure (b : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.map (fun x => semicircleScale b * Real.sqrt x) semicircleSquareLaw +
    (2 : ℝ≥0∞)⁻¹ • Measure.map (fun x => -(semicircleScale b * Real.sqrt x)) semicircleSquareLaw

theorem semicircleScale_nonneg (b : ℝ) : 0 ≤ semicircleScale b := by
  exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem semicircleScale_sq {b : ℝ} (hb : 0 ≤ b) : semicircleScale b ^ 2 = 4 * b := by
  rw [semicircleScale, mul_pow, Real.sq_sqrt hb]
  ring

instance semicircleMeasure_probability (b : ℝ) : IsProbabilityMeasure (semicircleMeasure b) := by
  have hp : IsProbabilityMeasure (Measure.map (fun x => semicircleScale b * Real.sqrt x) semicircleSquareLaw) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hm : IsProbabilityMeasure (Measure.map (fun x => -(semicircleScale b * Real.sqrt x)) semicircleSquareLaw) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  constructor
  simp only [semicircleMeasure, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← two_mul, mul_comm]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem ae_semicircleMeasure_abs_le (b : ℝ) : ∀ᵐ x ∂semicircleMeasure b, |x| ≤ semicircleScale b := by
  have hbound : ∀ᵐ x ∂semicircleSquareLaw, |semicircleScale b * Real.sqrt x| ≤ semicircleScale b := by
    filter_upwards [ae_semicircleSquareLaw_mem_Ioo] with x hx
    rw [abs_of_nonneg (mul_nonneg (semicircleScale_nonneg b) (Real.sqrt_nonneg _))]
    exact mul_le_of_le_one_right (semicircleScale_nonneg b) ((Real.sqrt_le_one).mpr hx.2.le)
  have hp : ∀ᵐ x ∂Measure.map (fun y => semicircleScale b * Real.sqrt y) semicircleSquareLaw,
      |x| ≤ semicircleScale b := by
    apply (ae_map_iff (by fun_prop) (measurableSet_le measurable_norm measurable_const)).mpr
    simpa only [Real.norm_eq_abs] using! hbound
  have hm : ∀ᵐ x ∂Measure.map (fun y => -(semicircleScale b * Real.sqrt y)) semicircleSquareLaw,
      |x| ≤ semicircleScale b := by
    apply (ae_map_iff (by fun_prop) (measurableSet_le measurable_norm measurable_const)).mpr
    simpa only [abs_neg, Real.norm_eq_abs] using! hbound
  rw [semicircleMeasure, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure hp _, Measure.ae_smul_measure hm _⟩

theorem semicircleMeasure_power_integrable (b : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (semicircleMeasure b) := by
  apply (integrable_const (semicircleScale b ^ n)).mono' (measurable_id.pow_const n).aestronglyMeasurable
  filter_upwards [ae_semicircleMeasure_abs_le b] with x hx
  simpa only [Real.norm_eq_abs, abs_pow] using! pow_le_pow_left₀ (abs_nonneg x) hx n

theorem integral_semicircleMeasure (b : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable f (semicircleMeasure b)) :
    (∫ x, f x ∂semicircleMeasure b) =
      (1 / 2 : ℝ) * ((∫ x, f (semicircleScale b * Real.sqrt x) ∂semicircleSquareLaw) +
        ∫ x, f (-(semicircleScale b * Real.sqrt x)) ∂semicircleSquareLaw) := by
  rw [semicircleMeasure, integrable_add_measure] at hi
  rw [semicircleMeasure, integral_add_measure hi.1 hi.2, integral_smul_measure, integral_smul_measure,
    integral_map (by fun_prop) hf.aestronglyMeasurable, integral_map (by fun_prop) hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

end EllipticLaw
