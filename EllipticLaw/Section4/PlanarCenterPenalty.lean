module

public import EllipticLaw.Appendix.PlanarLogKernel

/-! # A center-uniform bound for the logarithmic permanent penalty -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem log_one_add_inverse_activity_bound {M q : ℝ} (hM : 0 ≤ M) (hq : 0 ≤ q) :
    0 ≤ Real.log (1 + M / q) ∧
      Real.log (1 + M / q) ≤ Real.log (1 + M) + max 0 (-Real.log q) := by
  have hratio : 0 ≤ M / q := div_nonneg hM hq
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  by_cases hq0 : q = 0
  · simp only [hq0, div_zero, add_zero, Real.log_one, Real.log_zero, neg_zero, max_self, add_zero]
    exact Real.log_nonneg (by linarith)
  have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  by_cases hq1 : q ≤ 1
  · have hf : 1 + M / q ≤ (1 + M) / q := by
      apply (le_div_iff₀ hqpos).mpr
      have he := div_mul_cancel₀ M hq0
      nlinarith
    have hh := Real.log_le_log (by linarith : 0 < 1 + M / q) hf
    rw [Real.log_div (by linarith : 1 + M ≠ 0) hq0] at hh
    linarith [le_max_right 0 (-Real.log q)]
  · have hf : M / q ≤ M := by
      apply (div_le_iff₀ hqpos).mpr
      have hq1' : 1 ≤ q := le_of_lt (lt_of_not_ge hq1)
      nlinarith [mul_nonneg hM (sub_nonneg.mpr hq1')]
    have hh := Real.log_le_log (by linarith : 0 < 1 + M / q)
      (show 1 + M / q ≤ 1 + M by linarith)
    linarith [le_max_left 0 (-Real.log q)]

def centerLogPenalty (M : ℝ) (a z : ℂ) : ℝ := Real.log (1 + M / ‖z - a‖ ^ 2)

theorem centerLogPenalty_nonneg {M : ℝ} (hM : 0 ≤ M) (a z : ℂ) : 0 ≤ centerLogPenalty M a z :=
  (log_one_add_inverse_activity_bound hM (sq_nonneg ‖z - a‖)).1

theorem centerLogPenalty_measurable (M : ℝ) (a : ℂ) : Measurable (centerLogPenalty M a) := by
  unfold centerLogPenalty
  fun_prop

theorem centerLogPenalty_pointwise_bound {M : ℝ} (hM : 0 ≤ M) (a z : ℂ) :
    centerLogPenalty M a z ≤ Real.log (1 + M) + 2 * logCutoffGap 1 (z - a) := by
  have hh := (log_one_add_inverse_activity_bound hM (sq_nonneg ‖z - a‖)).2
  have he : max 0 (-Real.log (‖z - a‖ ^ 2)) = 2 * logCutoffGap 1 (z - a) := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    unfold logCutoffGap
    rw [Real.log_one, zero_sub]
    have hi : -(2 * Real.log ‖z - a‖) = 2 * (-Real.log ‖z - a‖) := by ring
    rw [hi, mul_max_of_nonneg 0 _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]
  exact hh.trans_eq (by rw [he])

theorem centerLogPenalty_integrable_bound {M : ℝ} (hM : 0 ≤ M) (a : ℂ) (E : Set ℂ)
    [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] :
    IntegrableOn (centerLogPenalty M a) E ∧
      (∫ z in E, centerLogPenalty M a z) ≤
        ((volume : Measure ℂ).restrict E).real Set.univ * Real.log (1 + M) + Real.pi := by
  have hg := planar_negative_log_restrict_bound a E
  have hUpper := (integrable_const (Real.log (1 + M))).add (hg.1.const_mul 2)
  have hi : IntegrableOn (centerLogPenalty M a) E := hUpper.mono_nonneg
    (centerLogPenalty_measurable M a).aestronglyMeasurable
    (ae_of_all _ (centerLogPenalty_nonneg hM a)) (ae_of_all _ (centerLogPenalty_pointwise_bound hM a))
  refine ⟨hi, ?_⟩
  have hh := integral_mono hi hUpper (centerLogPenalty_pointwise_bound hM a)
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) (hg.1.const_mul 2), integral_const, integral_const_mul] at hh
  simp only [smul_eq_mul] at hh
  linarith [hg.2]

end EllipticLaw.Section4
