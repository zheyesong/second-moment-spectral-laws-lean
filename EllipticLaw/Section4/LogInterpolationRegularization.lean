module

public import EllipticLaw.Section4.LogInterpolationCorrection

/-! # Positive regularization of available-column logarithmic weights -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem affine_log_argument_pos {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - t) * b + t * a := by
  have hh := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab)
  nlinarith

theorem log_interpolation_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => Real.log ((1 - t) * b + t * a)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hc : ContinuousOn (fun t : ℝ => (1 - t) * b + t * a) (Icc (0 : ℝ) 1) := by fun_prop
  exact hc.log (fun t ht => (affine_log_argument_pos ha hab ht).ne')

theorem integral_log_interpolation_regularized_upper {a b δ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 ≤ δ) :
    (∫ t in (0 : ℝ)..1, Real.log ((1 - t) * b + t * a)) ≤
      Real.log (b + δ) - 1 + Real.sqrt (a / (b + δ)) := by
  have hab' : a ≤ b + δ := by linarith
  have hh : (∫ t in (0 : ℝ)..1, Real.log ((1 - t) * b + t * a)) ≤
      ∫ t in (0 : ℝ)..1, Real.log ((1 - t) * (b + δ) + t * a) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (log_interpolation_intervalIntegrable ha hab) (log_interpolation_intervalIntegrable ha hab')
    intro t ht
    apply Real.log_le_log (affine_log_argument_pos ha hab ht)
    have hh := mul_nonneg (sub_nonneg.mpr ht.2) hδ
    nlinarith
  exact hh.trans (integral_log_interpolation_upper ha hab')

end EllipticLaw.Section4
