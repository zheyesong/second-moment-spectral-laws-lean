module

public import EllipticLaw.Section4.PlanarLocalL1
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Logarithmic tails imply tightness and weak subsequential compactness -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem norm_tail_logarithmic_bound (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {r : ℝ} (hr : 1 ≤ r) :
    Real.log 2 * ν.real {w : ℂ | 2 * r ≤ ‖w‖} ≤ ∫ w, logarithmicTailKernel r w ∂ν := by
  let A := {w : ℂ | 2 * r ≤ ‖w‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_norm
  have hInd : Integrable (A.indicator (fun _ => (1 : ℝ))) ν := (integrable_const (1 : ℝ)).indicator hA
  have hPoint (w : ℂ) : Real.log 2 * A.indicator (fun _ => (1 : ℝ)) w ≤ logarithmicTailKernel r w := by
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw, mul_one]
      have hr0 : 0 < r := by linarith
      have hw' : 2 * r ≤ ‖w‖ := hw
      have hn : r ≤ ‖w‖ := by linarith
      have hh := Real.log_le_log (by positivity : 0 < 2 * r) hw'
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr0.ne'] at hh
      simp only [logarithmicTailKernel, max_eq_right hn]
      linarith
    · rw [Set.indicator_of_notMem hw, mul_zero]
      exact logarithmicTailKernel_nonneg (by linarith : 0 < r) w
  have hh := integral_mono (hInd.const_mul (Real.log 2))
    (logarithmicTailKernel_integrable ν hLog hr) hPoint
  rw [integral_const_mul, integral_indicator hA, integral_const, smul_eq_mul, mul_one] at hh
  simpa only [Measure.real, Measure.restrict_apply_univ] using! hh

theorem uniformCutoffTight_of_logarithmic_tails (ν : ℕ → Measure ℂ)
    [∀ n, IsProbabilityMeasure (ν n)]
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (ν n))
    (hTail : UniformLogarithmicTails ν) : UniformCutoffTight ν := by
  intro η hη
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨r, hr, hN⟩ := hTail (η * Real.log 2 / 2) (by positivity)
  refine ⟨2 * r, ?_⟩
  filter_upwards [hN] with n hn
  have h₁ := cutoffDeficit_le_norm_tail (ν n) (2 * r)
  have h₂ := norm_tail_logarithmic_bound (ν n) (hLog n) hr
  nlinarith

theorem norm_compl_cutoff_bound (ν : Measure ℂ) [IsProbabilityMeasure ν] (T : ℝ) :
    ν.real (Metric.closedBall (0 : ℂ) (T + 1))ᶜ ≤ cutoffDeficit ν T := by
  let A := (Metric.closedBall (0 : ℂ) (T + 1))ᶜ
  have hA : MeasurableSet A := measurableSet_closedBall.compl
  have hi := compactDiskCutoff_integrable ν T
  have hInd : Integrable (A.indicator (fun _ => (1 : ℝ))) ν := (integrable_const (1 : ℝ)).indicator hA
  have hPoint (w : ℂ) : A.indicator (fun _ => (1 : ℝ)) w ≤ 1 - compactDiskCutoff T w := by
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw]
      have hn : T + 1 ≤ ‖w‖ := by
        have hh : ¬ ‖w‖ ≤ T + 1 := by simpa only [A, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using! hw
        exact (lt_of_not_ge hh).le
      rw [compactDiskCutoff_eq_zero hn]
      norm_num
    · rw [Set.indicator_of_notMem hw]
      linarith [compactDiskCutoff_le_one T w]
  have hh := integral_mono hInd ((integrable_const (1 : ℝ)).sub hi) hPoint
  change (∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂ν) ≤ ∫ w, (1 - compactDiskCutoff T w) ∂ν at hh
  have hMass : (∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂ν) = ν.real A := by
    rw [integral_indicator hA, integral_const, smul_eq_mul, mul_one]
    simp only [Measure.real, Measure.restrict_apply_univ]
  rw [hMass, integral_sub (integrable_const _) hi] at hh
  have hOne : (∫ _ : ℂ, (1 : ℝ) ∂ν) = 1 := by simp
  rw [hOne] at hh
  exact hh

end EllipticLaw.Section4
