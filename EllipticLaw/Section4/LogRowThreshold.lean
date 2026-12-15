module

public import EllipticLaw.Section4.LogarithmicRowTails

/-! # A fixed positive activity threshold preserves bounded logarithmic row averages -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem log_row_threshold_bound {d q₀ : ℝ} (hd : 0 ≤ d) (hq₀ : 0 < q₀) :
    Real.log (1 + d / q₀) ≤ Real.log (1 + d) + Real.log (max 1 (1 / q₀)) := by
  let K := max 1 (1 / q₀)
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hr : 1 + d / q₀ ≤ (1 + d) * K := by
    have hh := mul_le_mul_of_nonneg_left (le_max_right 1 (1 / q₀)) hd
    rw [mul_one_div] at hh
    dsimp only [K] at *
    nlinarith
  have hh := Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hd hq₀.le)) hr
  rw [Real.log_mul (by positivity : (1 + d) ≠ 0) hK0.ne'] at hh
  exact hh

theorem sum_log_row_threshold_bound {ι : Type*} [Fintype ι] (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) {q₀ : ℝ} (hq₀ : 0 < q₀) :
    (∑ i, Real.log (1 + rowVarianceSum S i / q₀)) ≤
      (∑ i, Real.log (1 + rowVarianceSum S i)) + Fintype.card ι * Real.log (max 1 (1 / q₀)) := by
  classical
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_row_threshold_bound (rowVarianceSum_nonneg S hS i) hq₀)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hh

theorem GeneralProfileSequence.log_row_threshold_linear_bound (S : GeneralProfileSequence)
    (h : HasBoundedLogRowAverage S) {q₀ : ℝ} (hq₀ : 0 < q₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (∑ i, Real.log (1 + rowVarianceSum (S.S n) i / q₀)) ≤ C * (n + 1 : ℝ) := by
  obtain ⟨B, hB⟩ := h
  let K := Real.log (max 1 (1 / q₀))
  have hK : 0 ≤ K := Real.log_nonneg (le_max_left _ _)
  refine ⟨|B| + K, add_nonneg (abs_nonneg _) hK, ?_⟩
  intro n
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hb := hB (Set.mem_range_self (f := fun n => averageLogRows (S.S n) 1) n)
  have hb' : (∑ i, Real.log (1 + rowVarianceSum (S.S n) i)) / (n + 1 : ℝ) ≤ B := by
    simpa only [averageLogRows, one_pow, div_one, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hb
  have hsum := (div_le_iff₀ hn).mp hb'
  have hh := sum_log_row_threshold_bound (S.S n) (S.nonneg n) hq₀
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hh
  change (∑ i, Real.log (1 + rowVarianceSum (S.S n) i / q₀)) ≤ (|B| + K) * (n + 1 : ℝ)
  dsimp only [K] at *
  nlinarith [le_abs_self B]

end EllipticLaw.Section4
