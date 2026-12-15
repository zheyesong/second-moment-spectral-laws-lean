module

public import EllipticLaw.Appendix.UnitSemicircleDensity

/-! # The comparison law has the classical semicircle density -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def semicircleDensity (b x : ℝ) : ℝ := Real.sqrt (4 * b - x ^ 2) / (2 * Real.pi * b)

@[fun_prop] theorem semicircleDensity_measurable (b : ℝ) : Measurable (semicircleDensity b) := by
  unfold semicircleDensity
  fun_prop

theorem semicircleDensity_nonneg {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 ≤ semicircleDensity b x := by
  exact div_nonneg (Real.sqrt_nonneg _) (by positivity)

theorem semicircleScale_pos {b : ℝ} (hb : 0 < b) : 0 < semicircleScale b :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr hb)

theorem semicircleDensity_scaling {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (semicircleScale b)⁻¹ * unitSemicircleDensity ((semicircleScale b)⁻¹ * x) =
      semicircleDensity b x := by
  have ha := semicircleScale_pos hb
  have hasq := semicircleScale_sq hb.le
  have harg : 1 - ((semicircleScale b)⁻¹ * x) ^ 2 =
      (4 * b - x ^ 2) / (semicircleScale b) ^ 2 := by
    rw [← hasq]
    field_simp
  unfold unitSemicircleDensity semicircleDensity
  rw [harg, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq ha.le]
  field_simp [ha.ne', hb.ne', Real.pi_ne_zero]
  rw [hasq]
  ring

theorem semicircleMeasure_density {b : ℝ} (hb : 0 < b) :
    semicircleMeasure b = volume.withDensity (fun x => ENNReal.ofReal (semicircleDensity b x)) := by
  have ha := semicircleScale_pos hb
  have he := map_withDensity_measurableEquiv (MeasurableEquiv.mulLeft₀ (semicircleScale b) ha.ne')
    (volume : Measure ℝ) (fun x => ENNReal.ofReal (unitSemicircleDensity x)) (by fun_prop)
  simp only [MeasurableEquiv.coe_mulLeft₀, MeasurableEquiv.symm_mulLeft₀] at he
  rw [semicircleMeasure_eq_map_unit, unitSemicircleMeasure_density, he,
    Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), withDensity_smul_measure,
    ← withDensity_smul _ (by fun_prop)]
  apply withDensity_congr_ae
  apply ae_of_all
  intro x
  change ENNReal.ofReal ((semicircleScale b)⁻¹) *
      ENNReal.ofReal (unitSemicircleDensity ((semicircleScale b)⁻¹ * x)) = _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), semicircleDensity_scaling hb x]

theorem semicircleMeasure_zero : semicircleMeasure 0 = Measure.dirac (0 : ℝ) := by
  have hs : semicircleScale 0 = 0 := by simp [semicircleScale]
  simp only [semicircleMeasure, hs, zero_mul, neg_zero, Measure.map_const, measure_univ,
    one_smul, ← add_smul]
  have hh : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [hh, one_smul]

theorem semicircleDensity_integrable {b : ℝ} (hb : 0 < b) : Integrable (semicircleDensity b) volume := by
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) (semicircleMeasure b) := integrable_const _
  rw [semicircleMeasure_density hb] at hi
  have h := (integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure ℝ))
    (by fun_prop : Measurable (fun x => ENNReal.ofReal (semicircleDensity b x)))
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hi
  simpa only [ENNReal.toReal_ofReal (semicircleDensity_nonneg hb _), smul_eq_mul, mul_one] using! h

theorem integral_semicircleDensity {b : ℝ} (hb : 0 < b) :
    (∫ x, semicircleDensity b x) = 1 := by
  have h : (∫ x, (1 : ℝ) ∂semicircleMeasure b) = 1 := by simp
  rw [semicircleMeasure_density hb,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at h
  simpa only [ENNReal.toReal_ofReal (semicircleDensity_nonneg hb _), smul_eq_mul, mul_one] using! h

end EllipticLaw
