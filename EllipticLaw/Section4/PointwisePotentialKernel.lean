module
public import EllipticLaw.Section4.DiskAveragePointwise
public import EllipticLaw.Section4.DiskPotentialTail

/-! # Elementary bounds for shrinking logarithmic disk kernels -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def potentialRecoveryRadius (n : ℕ) : ℝ := Real.exp (-(n : ℝ))
theorem potentialRecoveryRadius_pos (n : ℕ) : 0 < potentialRecoveryRadius n := Real.exp_pos _
theorem potentialRecoveryRadius_le_one (n : ℕ) : potentialRecoveryRadius n ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (by simp)
theorem potentialRecoveryRadius_tendsto : Tendsto potentialRecoveryRadius atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

theorem diskLogPotential_positive_majorant {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (z w : ℂ) :
    diskLogPotential R (w - z) ≤ Real.log (1 + ‖z‖) + Real.log (1 + ‖w‖) := by
  have hC : 0 ≤ Real.log (1 + ‖z‖) + Real.log (1 + ‖w‖) :=
    add_nonneg (Real.log_nonneg (by linarith [norm_nonneg z]))
      (Real.log_nonneg (by linarith [norm_nonneg w]))
  rw [diskLogPotential_formula hR]
  split_ifs with h
  · have hsq : ‖w - z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hfrac : ‖w - z‖ ^ 2 / (2 * R ^ 2) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * R ^ 2)).mpr
      nlinarith
    have hlog : Real.log R ≤ 0 := Real.log_nonpos hR.le hR1
    linarith
  · have h := log_norm_sub_positive_bound z w (norm_nonneg z) (le_refl _)
    rw [norm_sub_rev] at h
    exact (le_max_right 0 _).trans h

theorem diskLogPotential_recovery_tendsto {w : ℂ} (hw : w ≠ 0) :
    Tendsto (fun n => diskLogPotential (potentialRecoveryRadius n) w) atTop (nhds (Real.log ‖w‖)) := by
  have h := potentialRecoveryRadius_tendsto.eventually (gt_mem_nhds (norm_pos_iff.mpr hw))
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with n hn
  exact (diskLogPotential_eq_log_of_norm_ge (potentialRecoveryRadius_pos n) hn.le).symm

theorem diskLogPotential_zero_recovery (n : ℕ) :
    diskLogPotential (potentialRecoveryRadius n) 0 = -(n : ℝ) - 1 / 2 := by
  rw [diskLogPotential_formula (potentialRecoveryRadius_pos n), norm_zero,
    if_pos (potentialRecoveryRadius_pos n).le]
  norm_num [potentialRecoveryRadius, Real.log_exp]

end EllipticLaw.Section4
