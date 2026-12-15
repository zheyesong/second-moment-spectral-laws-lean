module

public import EllipticLaw.Basic

/-! # A compact continuous cutoff equal to one on a prescribed disk -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def compactDiskCutoff (T : ℝ) (z : ℂ) : ℝ := max 0 (min 1 (T + 1 - ‖z‖))

@[fun_prop] theorem continuous_compactDiskCutoff (T : ℝ) : Continuous (compactDiskCutoff T) := by
  unfold compactDiskCutoff
  fun_prop

theorem compactDiskCutoff_nonneg (T : ℝ) (z : ℂ) : 0 ≤ compactDiskCutoff T z := le_max_left _ _

theorem compactDiskCutoff_le_one (T : ℝ) (z : ℂ) : compactDiskCutoff T z ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem compactDiskCutoff_eq_one {T : ℝ} {z : ℂ} (hz : ‖z‖ ≤ T) : compactDiskCutoff T z = 1 := by
  rw [compactDiskCutoff, min_eq_left (by linarith : 1 ≤ T + 1 - ‖z‖), max_eq_right (by norm_num)]

theorem compactDiskCutoff_eq_zero {T : ℝ} {z : ℂ} (hz : T + 1 ≤ ‖z‖) : compactDiskCutoff T z = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

theorem hasCompactSupport_compactDiskCutoff (T : ℝ) : HasCompactSupport (compactDiskCutoff T) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (T + 1))
  intro z hz
  apply compactDiskCutoff_eq_zero
  have hh : ¬ ‖z‖ ≤ T + 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using! hz
  exact (lt_of_not_ge hh).le

end EllipticLaw
