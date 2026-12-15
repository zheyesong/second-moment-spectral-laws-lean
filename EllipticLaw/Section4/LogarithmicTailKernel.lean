module

public import EllipticLaw.Section4.BoundedMeanProbability

/-! # The positive logarithmic tail used in the local-potential criterion -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def logarithmicTailKernel (r : ℝ) (w : ℂ) : ℝ := Real.log (max r ‖w‖) - Real.log r

theorem logarithmicTailKernel_nonneg {r : ℝ} (hr : 0 < r) (w : ℂ) :
    0 ≤ logarithmicTailKernel r w := by
  exact sub_nonneg.mpr (Real.log_le_log hr (le_max_left _ _))

theorem logarithmicTailKernel_continuous {r : ℝ} (hr : 0 < r) :
    Continuous (logarithmicTailKernel r) := by
  unfold logarithmicTailKernel
  exact ((continuous_const.max continuous_norm).log (fun w => (hr.trans_le (le_max_left _ _)).ne')).sub continuous_const

theorem logarithmicTailKernel_eq_zero {r : ℝ} {w : ℂ} (hw : ‖w‖ ≤ r) :
    logarithmicTailKernel r w = 0 := by simp only [logarithmicTailKernel, max_eq_left hw, sub_self]

theorem logarithmicTailKernel_antitone {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (w : ℂ) :
    logarithmicTailKernel s w ≤ logarithmicTailKernel r w := by
  by_cases hws : ‖w‖ ≤ s
  · rw [logarithmicTailKernel_eq_zero hws]
    exact logarithmicTailKernel_nonneg hr w
  · have hwr : r ≤ ‖w‖ := hrs.trans (le_of_not_ge hws)
    have hs := hr.trans_le hrs
    simp only [logarithmicTailKernel, max_eq_right (le_of_not_ge hws), max_eq_right hwr]
    linarith [Real.log_le_log hr hrs]

theorem logarithmicTailKernel_le_logmoment {r : ℝ} (hr : 1 ≤ r) (w : ℂ) :
    logarithmicTailKernel r w ≤ Real.log (1 + ‖w‖) := by
  have hr0 : 0 < r := by linarith
  by_cases hw : ‖w‖ ≤ r
  · rw [logarithmicTailKernel_eq_zero hw]
    exact Real.log_nonneg (by linarith [norm_nonneg w])
  · have hn : 0 < ‖w‖ := hr0.trans (lt_of_not_ge hw)
    have hh := Real.log_le_log hn (show ‖w‖ ≤ 1 + ‖w‖ by linarith)
    simp only [logarithmicTailKernel, max_eq_right (le_of_not_ge hw)]
    linarith [Real.log_nonneg hr]

theorem logarithmicTailKernel_integrable (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {r : ℝ} (hr : 1 ≤ r) :
    Integrable (logarithmicTailKernel r) ν := by
  exact (log_one_add_norm_integrable ν hLog).mono_nonneg
    (logarithmicTailKernel_continuous (by linarith : 0 < r)).measurable.aestronglyMeasurable
    (ae_of_all ν (logarithmicTailKernel_nonneg (by linarith : 0 < r)))
    (ae_of_all ν (logarithmicTailKernel_le_logmoment hr))

theorem logarithmicTailKernel_le_disk_excess {r : ℝ} (hr : 0 < r) (w : ℂ) :
    logarithmicTailKernel r w ≤ diskLogPotential r w - diskLogBaseline r := by
  by_cases hw : ‖w‖ ≤ r
  · rw [logarithmicTailKernel_eq_zero hw, diskLogPotential_formula hr, if_pos hw]
    dsimp only [diskLogBaseline]
    have hh : 0 ≤ ‖w‖ ^ 2 / (2 * r ^ 2) := by positivity
    linarith
  · rw [diskLogPotential_eq_log_of_norm_ge hr (le_of_not_ge hw)]
    dsimp only [logarithmicTailKernel, diskLogBaseline]
    rw [max_eq_right (le_of_not_ge hw)]
    linarith

theorem logarithmic_tail_le_disk_excess (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {r : ℝ} (hr : 1 ≤ r) :
    (∫ w, logarithmicTailKernel r w ∂ν) ≤ diskAverage r (measureLogPotential ν) 0 - diskLogBaseline r := by
  have hr0 : 0 < r := by linarith
  have hi := logmoment_measure_diskLogPotential_integrable ν hLog 0 hr0
  simp only [sub_zero] at hi
  have hh := integral_mono (logarithmicTailKernel_integrable ν hLog hr)
    (hi.sub (integrable_const _)) (logarithmicTailKernel_le_disk_excess hr0)
  change (∫ w, logarithmicTailKernel r w ∂ν) ≤ ∫ w, (diskLogPotential r w - diskLogBaseline r) ∂ν at hh
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at hh
  have he := diskAverage_logmoment_measureLogPotential ν hLog 0 hr0
  simp only [sub_zero] at he
  exact hh.trans_eq (congrArg (fun x : ℝ => x - diskLogBaseline r) he.symm)

theorem logarithmic_tail_nat_tendsto_zero (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    Tendsto (fun n : ℕ => ∫ w, logarithmicTailKernel (n + 1 : ℝ) w ∂ν) atTop (nhds 0) := by
  have hPoint (w : ℂ) : Tendsto (fun n : ℕ => logarithmicTailKernel (n + 1 : ℝ) w) atTop (nhds 0) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖w‖
    have he : ∀ᶠ n : ℕ in atTop, logarithmicTailKernel (n + 1 : ℝ) w = 0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      apply logarithmicTailKernel_eq_zero
      have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    exact hn.symm
  have hh := tendsto_integral_of_dominated_convergence (μ := ν) (fun w : ℂ => Real.log (1 + ‖w‖))
    (fun n : ℕ => (logarithmicTailKernel_continuous (show 0 < (n + 1 : ℝ) by positivity)).measurable.aestronglyMeasurable)
    (log_one_add_norm_integrable ν hLog) (fun n => ae_of_all ν (fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (logarithmicTailKernel_nonneg (by positivity : 0 < (n + 1 : ℝ)) w)]
      exact logarithmicTailKernel_le_logmoment (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ n + 1) w)) (ae_of_all ν hPoint)
  simpa only [integral_zero] using! hh

end EllipticLaw.Section4
