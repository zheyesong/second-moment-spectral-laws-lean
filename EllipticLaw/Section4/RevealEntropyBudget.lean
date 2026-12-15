module

public import EllipticLaw.Section4.RevealHistories

/-! # The entropy budget and the covariance estimate (4.30)

Uniformly choosing a reveal depth among the first `m` depths gives an
expected squared covariance sum at most `N^2 log(2)/(8m)`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]

theorem revealHistory_information_telescope (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) :
    (Fintype.card ι : ℝ)⁻¹ *
      (∑ k ∈ Finset.range m, revealHistoryAverage P bits k (fun Q => coordinateInformationSum Q bits)) =
        coordinateEntropySum P bits - revealHistoryAverage P bits m (fun Q => coordinateEntropySum Q bits) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, revealHistoryAverage_zero, sub_self]
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hh := revealHistory_entropy_drop P bits m
      linarith

theorem revealHistory_information_budget (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) :
    (∑ k ∈ Finset.range m, revealHistoryAverage P bits k (fun Q => coordinateInformationSum Q bits)) ≤
      (Fintype.card ι : ℝ) ^ 2 * Real.log 2 := by
  have he := revealHistory_information_telescope P bits m
  have hn := revealHistoryAverage_nonneg P bits m (fun Q => coordinateEntropySum Q bits)
    (fun Q => coordinateEntropySum_nonneg Q bits)
  have hu := coordinateEntropySum_le P bits
  have hN : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh : (Fintype.card ι : ℝ)⁻¹ *
      (∑ k ∈ Finset.range m, revealHistoryAverage P bits k (fun Q => coordinateInformationSum Q bits)) ≤
        (Fintype.card ι : ℝ) * Real.log 2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hh hN.le
  rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at hm
  nlinarith

theorem revealHistory_covariance_budget (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) :
    8 * (∑ k ∈ Finset.range m,
      revealHistoryAverage P bits k (fun Q => coordinateCovarianceSqSum Q bits)) ≤
        (Fintype.card ι : ℝ) ^ 2 * Real.log 2 := by
  have hh : 8 * (∑ k ∈ Finset.range m,
      revealHistoryAverage P bits k (fun Q => coordinateCovarianceSqSum Q bits)) ≤
        ∑ k ∈ Finset.range m, revealHistoryAverage P bits k (fun Q => coordinateInformationSum Q bits) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [← revealHistoryAverage_mul]
    exact revealHistoryAverage_mono P bits k _ _ (fun Q => coordinateCovarianceSqSum_bound Q bits)
  exact hh.trans (revealHistory_information_budget P bits m)

theorem uniform_reveal_covariance_budget (P : FiniteLaw α) (bits : ι → α → Bool)
    {m : ℕ} (hm : 0 < m) :
    (∑ k ∈ Finset.range m, revealHistoryAverage P bits k (fun Q => coordinateCovarianceSqSum Q bits)) / m ≤
      (Fintype.card ι : ℝ) ^ 2 * Real.log 2 / (8 * m) := by
  have hh := revealHistory_covariance_budget P bits m
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  apply (div_le_iff₀ hm').mpr
  have he : ((Fintype.card ι : ℝ) ^ 2 * Real.log 2 / (8 * m)) * m =
      ((Fintype.card ι : ℝ) ^ 2 * Real.log 2) / 8 := by field_simp
  rw [he]
  linarith

end EllipticLaw.Section4
