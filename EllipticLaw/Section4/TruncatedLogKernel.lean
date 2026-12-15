module

public import EllipticLaw.Section4.LogarithmicTailKernel

/-! # The doubly truncated kernel in the proof of Corollary 4.2 -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def truncatedLogKernel (δ r : ℝ) (v : ℂ) : ℝ :=
  min (Real.log (2 * r)) (Real.log (max δ ‖v‖))

theorem truncatedLogKernel_continuous {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Continuous (truncatedLogKernel δ r) := by
  unfold truncatedLogKernel
  exact continuous_const.min ((continuous_const.max continuous_norm).log
    (fun v => (hδ.trans_le (le_max_left _ _)).ne'))

theorem truncatedLogKernel_bounds {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 1 ≤ r) (v : ℂ) :
    Real.log δ ≤ truncatedLogKernel δ r v ∧ truncatedLogKernel δ r v ≤ Real.log (2 * r) := by
  constructor
  · apply le_min
    · exact Real.log_le_log hδ (by linarith)
    · exact Real.log_le_log hδ (le_max_left _ _)
  · exact min_le_left _ _

theorem truncatedLogKernel_abs_bound {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 1 ≤ r) (v : ℂ) :
    |truncatedLogKernel δ r v| ≤ |Real.log δ| + |Real.log (2 * r)| := by
  have hh := truncatedLogKernel_bounds hδ hδ1 hr v
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (Real.log (2 * r)), neg_abs_le (Real.log δ),
    abs_nonneg (Real.log δ), abs_nonneg (Real.log (2 * r))]

theorem truncatedLogKernel_error_bound {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : 1 ≤ r) (z w : ℂ) (hz : ‖z‖ ≤ r) (hzw : z - w ≠ 0) :
    |Real.log ‖z - w‖ - truncatedLogKernel δ r (z - w)| ≤
      logCutoffGap δ (z - w) + logarithmicTailKernel r w := by
  have hn : 0 < ‖z - w‖ := norm_pos_iff.mpr hzw
  have hr0 : 0 < r := by linarith
  have hc : Real.log δ ≤ Real.log (2 * r) := Real.log_le_log hδ (by linarith)
  have hTail := logarithmicTailKernel_nonneg hr0 w
  by_cases hLow : ‖z - w‖ ≤ δ
  · have hl := Real.log_le_log hn hLow
    rw [truncatedLogKernel, max_eq_left hLow, min_eq_right hc, abs_of_nonpos (by linarith),
      logCutoffGap, max_eq_right (by linarith)]
    linarith
  · have hHighδ := le_of_not_ge hLow
    rw [truncatedLogKernel, max_eq_right hHighδ]
    by_cases hHigh : Real.log (2 * r) ≤ Real.log ‖z - w‖
    · rw [min_eq_left hHigh, abs_of_nonneg (by linarith)]
      have hnorm : ‖z - w‖ ≤ 2 * max r ‖w‖ := by
        have ht := norm_sub_le z w
        linarith [le_max_left r ‖w‖, le_max_right r ‖w‖]
      have hlog := Real.log_le_log hn hnorm
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (hr0.trans_le (le_max_left _ _)))] at hlog
      have hCeil : Real.log (2 * r) = Real.log 2 + Real.log r := Real.log_mul (by norm_num) hr0.ne'
      dsimp only [logarithmicTailKernel]
      linarith [logCutoffGap_nonneg δ (z - w)]
    · rw [min_eq_right (le_of_not_ge hHigh), sub_self, abs_zero]
      exact add_nonneg (logCutoffGap_nonneg δ (z - w)) hTail

def truncatedLogPotential (ν : Measure ℂ) (δ r : ℝ) (z : ℂ) : ℝ :=
  ∫ w, truncatedLogKernel δ r (z - w) ∂ν

theorem truncatedLogKernel_integrable (ν : Measure ℂ) [IsFiniteMeasure ν]
    {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 1 ≤ r) (z : ℂ) :
    Integrable (fun w => truncatedLogKernel δ r (z - w)) ν :=
  bounded_real_function_integrable ν _
    ((truncatedLogKernel_continuous hδ r).measurable.comp (measurable_const.sub measurable_id))
    _ (fun w => truncatedLogKernel_abs_bound hδ hδ1 hr (z - w))

theorem truncatedLogPotential_measurable (ν : Measure ℂ) [SFinite ν] (δ r : ℝ) :
    Measurable (truncatedLogPotential ν δ r) := by
  have hm : Measurable (fun p : ℂ × ℂ => truncatedLogKernel δ r (p.2 - p.1)) := by
    unfold truncatedLogKernel
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

end EllipticLaw.Section4
