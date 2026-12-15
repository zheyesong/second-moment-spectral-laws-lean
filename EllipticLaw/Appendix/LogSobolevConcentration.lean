module

public import EllipticLaw.Appendix.LogSobolevExponential
public import EllipticLaw.Appendix.SubgaussianFourthMoment

/-! # Centered sub-Gaussian concentration for bounded laws with log-Sobolev inequality -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem HasLogSobolev.centered_subgaussian {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C L : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C)
    {F : Coordinates d → ℝ} (hF : ContDiff ℝ 1 F)
    (hL : ∀ᵐ x ∂μ, ‖fderiv ℝ F x‖ ≤ L) :
    HasSubgaussianMGF (fun x => F x - ∫ y, F y ∂μ)
      ⟨C * L ^ 2 / 2, div_nonneg (mul_nonneg hLSI.1 (sq_nonneg L)) (by norm_num)⟩ μ := by
  let G : Coordinates d → ℝ := fun x => F x - ∫ y, F y ∂μ
  have hG : ContDiff ℝ 1 G := hF.sub contDiff_const
  have hGi : Integrable F μ := continuous_integrable_of_ae_norm_le μ hs hF.continuous
  have hmean : (∫ x, G x ∂μ) = 0 := by
    dsimp only [G]
    rw [integral_sub hGi (integrable_const _)]
    simp
  have hDG : ∀ᵐ x ∂μ, ‖fderiv ℝ G x‖ ≤ L := by
    simpa only [G, fderiv_sub_const] using! hL
  refine ⟨fun t => continuous_integrable_of_ae_norm_le μ hs
      ((continuous_const.mul hG.continuous).rexp), fun t => ?_⟩
  have hM : 0 < mgf G μ t := mgf_pos
    (continuous_integrable_of_ae_norm_le μ hs ((continuous_const.mul hG.continuous).rexp))
  have hb := hLSI.log_mgf_bound μ hs hG hDG t
  rw [hmean, mul_zero, zero_add] at hb
  have he := Real.exp_le_exp.mpr hb
  rw [Real.exp_log hM] at he
  change mgf G μ t ≤ Real.exp ((C * L ^ 2 / 2) * t ^ 2 / 2)
  convert he using 1
  congr 1
  ring

theorem HasLogSobolev.centered_upper_tail {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C L : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C)
    {F : Coordinates d → ℝ} (hF : ContDiff ℝ 1 F)
    (hL : ∀ᵐ x ∂μ, ‖fderiv ℝ F x‖ ≤ L) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ F x - ∫ y, F y ∂μ} ≤ Real.exp (-ε ^ 2 / (C * L ^ 2)) := by
  have hh := (hLSI.centered_subgaussian μ hs hF hL).measure_ge_le hε
  change μ.real {x | ε ≤ F x - ∫ y, F y ∂μ} ≤
    Real.exp (-ε ^ 2 / (2 * (C * L ^ 2 / 2))) at hh
  simpa only [show (2 : ℝ) * (C * L ^ 2 / 2) = C * L ^ 2 by ring] using hh

theorem HasLogSobolev.centered_lower_tail {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C L : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C)
    {F : Coordinates d → ℝ} (hF : ContDiff ℝ 1 F)
    (hL : ∀ᵐ x ∂μ, ‖fderiv ℝ F x‖ ≤ L) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ (∫ y, F y ∂μ) - F x} ≤ Real.exp (-ε ^ 2 / (C * L ^ 2)) := by
  have hh := (hLSI.centered_subgaussian μ hs hF hL).neg.measure_ge_le hε
  change μ.real {x | ε ≤ -(F x - ∫ y, F y ∂μ)} ≤
    Real.exp (-ε ^ 2 / (2 * (C * L ^ 2 / 2))) at hh
  simpa only [neg_sub, show (2 : ℝ) * (C * L ^ 2 / 2) = C * L ^ 2 by ring]
    using! hh

theorem HasLogSobolev.centered_fourthMoment {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C L : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C)
    {F : Coordinates d → ℝ} (hF : ContDiff ℝ 1 F)
    (hL : ∀ᵐ x ∂μ, ‖fderiv ℝ F x‖ ≤ L) :
    (∫ x, (F x - ∫ y, F y ∂μ) ^ 4 ∂μ) ≤
      12 * Real.exp (1 / 2) * C ^ 2 * L ^ 4 := by
  have hh := subgaussian_fourthMoment_bound μ (hLSI.centered_subgaussian μ hs hF hL)
  change (∫ x, (F x - ∫ y, F y ∂μ) ^ 4 ∂μ) ≤
    48 * Real.exp (1 / 2) * (C * L ^ 2 / 2) ^ 2 at hh
  convert hh using 1
  ring

end EllipticLaw
