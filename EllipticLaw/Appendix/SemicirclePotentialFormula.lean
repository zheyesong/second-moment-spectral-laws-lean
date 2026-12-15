module

public import EllipticLaw.Appendix.SemicircleLogKernel
public import EllipticLaw.Appendix.MatchingRootPotentialConvergence
public import EllipticLaw.Appendix.EllipticOptimization

/-! # The closed semicircle potential formula on the exterior quadratic branch -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem unitSemicircle_log_kernel_integrable {r : ℂ} (hr : ‖r‖ < 1) :
    Integrable (fun x : ℝ => Real.log ‖1 - 2 * (x : ℂ) * r + r ^ 2‖) unitSemicircleMeasure := by
  apply integrable_of_continuousOn_ae_Icc unitSemicircleMeasure ae_unitSemicircle_mem_Icc
  apply ContinuousOn.log
  · fun_prop
  · intro x hx
    exact norm_ne_zero_iff.mpr (Chebyshev_log_kernel_ne_zero hr hx)

theorem semicirclePotential_exterior_formula {b : ℝ} (hb : 0 ≤ b) (z g : ℂ)
    (hg : g ≠ 0) (hquad : (b : ℂ) * g ^ 2 - z * g + 1 = 0)
    (hbranch : Real.sqrt b * ‖g‖ < 1) :
    semicirclePotential b z = exteriorSemicircleFormula b g := by
  let r : ℂ := (Real.sqrt b : ℂ) * g
  have hr : ‖r‖ < 1 := by
    simpa only [r, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)] using! hbranch
  have hsq : r ^ 2 = (b : ℂ) * g ^ 2 := by
    dsimp only [r]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hb]
  have hprod (x : ℝ) : (z - (semicircleScale b * x : ℝ)) * g =
      1 - 2 * (x : ℂ) * r + r ^ 2 := by
    rw [hsq]
    dsimp only [r, semicircleScale]
    push_cast
    linear_combination -hquad
  have he (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      Real.log ‖z - (semicircleScale b * x : ℝ)‖ =
        -Real.log ‖g‖ + Real.log ‖1 - 2 * (x : ℂ) * r + r ^ 2‖ := by
    have hk := Chebyshev_log_kernel_ne_zero hr hx
    have hz : z - (semicircleScale b * x : ℝ) ≠ 0 := by
      intro hz
      have hh := hprod x
      rw [hz, zero_mul] at hh
      exact hk hh.symm
    have hh := congrArg (fun w : ℂ => Real.log ‖w‖) (hprod x)
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hg)] at hh
    linarith
  unfold semicirclePotential
  rw [semicircleMeasure_eq_map_unit, integral_map (by fun_prop)
    (by fun_prop : Measurable (fun x : ℝ => Real.log ‖z - (x : ℂ)‖)).aestronglyMeasurable]
  calc
    _ = ∫ x : ℝ, -Real.log ‖g‖ + Real.log ‖1 - 2 * (x : ℂ) * r + r ^ 2‖
        ∂unitSemicircleMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_unitSemicircle_mem_Icc] with x hx
      exact he x hx
    _ = -Real.log ‖g‖ + (r ^ 2).re / 2 := by
      rw [integral_add (integrable_const _) (unitSemicircle_log_kernel_integrable hr),
        integral_const, probReal_univ, one_smul, integral_unitSemicircle_log_kernel hr]
    _ = _ := by
      rw [hsq]
      simp only [exteriorSemicircleFormula, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring

theorem optimal_sampling_semicircle_potential_identity {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {z : ℂ} (hz : z ≠ 0) :
    -1 + samplingFraction ρ z - samplingFraction ρ z * Real.log (samplingFraction ρ z) +
      2 * samplingFraction ρ z * semicirclePotential (ρ * samplingFraction ρ z) z =
        2 * interiorPotential ρ z := by
  have hg : optimalSemicircleTransform ρ z ≠ 0 := by
    intro hg
    have hh := optimalSemicircleTransform_norm_identity hρ hρ1 hz
    norm_num [hg] at hh
  rw [semicirclePotential_exterior_formula
    (mul_nonneg hρ (samplingFraction_nonneg _ _)) z (optimalSemicircleTransform ρ z) hg
    (optimalSemicircleTransform_quadratic hρ hρ1 hz)
    (optimalSemicircleTransform_exterior_branch hρ hρ1 hz)]
  exact optimal_sampling_potential_identity hρ hρ1 hz

end EllipticLaw
