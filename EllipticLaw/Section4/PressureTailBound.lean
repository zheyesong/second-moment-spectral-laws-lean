module

public import EllipticLaw.Section4.ShiftedLogYoungBound

/-! # The finite permanent-pressure tail bound with a tunable Young parameter -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem averageLogRows_antitone_radius (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) : averageLogRows S R ≤ averageLogRows S r := by
  have hR : 0 < R := hr.trans_le hrR
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  have hd := rowVarianceSum_nonneg S hS i
  apply Real.log_le_log (show 0 < 1 + rowVarianceSum S i / R ^ 2 by positivity)
  apply add_le_add (le_refl 1)
  exact div_le_div_of_nonneg_left (rowVarianceSum_nonneg S hS i) (sq_pos_of_pos hr)
    (pow_le_pow_left₀ hr.le hrR 2)

theorem permanentPressure_tail_bound (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0) :
    permanentPressure S a z ≤ Real.log ‖z‖ + Real.log (1 + δ) / 2 + averageLogRows S ‖z‖ / 2 +
      (1 + (1 + δ⁻¹) * diagonalMeanSquare a) / (2 * (1 + δ) * ‖z‖ ^ 2) := by
  have hRow (i : ι) := shifted_log_variance_young_bound z (a i) (rowVarianceSum_nonneg S hS i) hδ hz
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (∑ i, (2 * Real.log ‖z‖ + Real.log (1 + δ) +
      Real.log (1 + rowVarianceSum S i / ‖z‖ ^ 2) +
        (1 + (1 + δ⁻¹) * ‖a i‖ ^ 2) / ((1 + δ) * ‖z‖ ^ 2))) / (2 * (Fintype.card ι : ℝ)) =
      Real.log ‖z‖ + Real.log (1 + δ) / 2 + averageLogRows S ‖z‖ / 2 +
        (1 + (1 + δ⁻¹) * diagonalMeanSquare a) / (2 * (1 + δ) * ‖z‖ ^ 2) := by
    unfold averageLogRows diagonalMeanSquare
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_div, ← Finset.mul_sum]
    field_simp <;> simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul] <;> ring
  apply (permanentPressure_le_rowLogPressureUpper S a hS z).trans
  change (∑ i, Real.log (1 + rowVarianceSum S i + ‖z - a i‖ ^ 2)) / (2 * (Fintype.card ι : ℝ)) ≤ _
  rw [← he]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hRow i)) (by positivity)

end EllipticLaw.Section4
