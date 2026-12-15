module

public import EllipticLaw.Appendix.DiagonalRepairCost
public import EllipticLaw.GaussianReduction

/-! # Appendix A.2: diagonal repair has vanishing normalized logarithmic cost -/

@[expose] public section

noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem diagonalRepair_pressure_difference_tendsto (S : ProfileSequence)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ) :
    Tendsto (fun n =>
      (Real.log (matchingPartition (addDiagonal (S.S n) (fun _ => S.epsilon n)) (ρ : ℂ) z) -
        Real.log (matchingPartition (S.S n) (ρ : ℂ) z)) / (n + 1 : ℝ)) atTop (nhds 0) := by
  have hbound (n : ℕ) := matchingPartition_diagonal_log_cost (S.S n) (S.stochastic n).nonneg
    (S.stochastic n).symmetric (fun i => ((S.stochastic n).row_sum i).le)
    ρ hρ hz (S.epsilon_nonneg n)
  apply squeeze_zero (g := fun n : ℕ => S.epsilon n / matchingDeletionScale ρ z ^ 2)
  · intro n
    exact div_nonneg (hbound n).1 (by positivity)
  · intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h := div_le_div_of_nonneg_right (hbound n).2 hn.le
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
    apply h.trans_eq
    field_simp
  · simpa only [zero_div] using S.vanishing.div_const (matchingDeletionScale ρ z ^ 2)

end EllipticLaw
