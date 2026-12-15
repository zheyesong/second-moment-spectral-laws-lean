module

public import EllipticLaw.Section4.ScalarPermanentPressure

/-! # Pointwise permanent-pressure upper bounds, including spectral centers -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def diagonalMeanSquare (a : ι → ℂ) : ℝ := (∑ i, ‖a i‖ ^ 2) / Fintype.card ι

theorem diagonalMeanSquare_nonneg (a : ι → ℂ) : 0 ≤ diagonalMeanSquare a := by
  unfold diagonalMeanSquare
  positivity

theorem rowLogPressureUpper_nonneg (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) :
    0 ≤ rowLogPressureUpper S a z := by
  unfold rowLogPressureUpper
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro i _
  exact Real.log_nonneg (by linarith [rowVarianceSum_nonneg S hS i, diagonalActivity_nonneg a z i])

theorem permanentPressure_le_rowLogPressureUpper (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) : permanentPressure S a z ≤ rowLogPressureUpper S a z := by
  let d := fun i => 1 + rowVarianceSum S i + diagonalActivity a z i
  have hd (i : ι) : 0 < d i := by dsimp [d]; linarith [rowVarianceSum_nonneg S hS i, diagonalActivity_nonneg a z i]
  have hBound : Matrix.permanent (activityMatrix S (diagonalActivity a z)) ≤ ∏ i, d i :=
    (activity_permanent_le_product S _ hS (diagonalActivity_nonneg a z)).trans
      (Finset.prod_le_prod₀ (fun i _ => add_nonneg (rowVarianceSum_nonneg S hS i) (diagonalActivity_nonneg a z i))
        (fun i _ => by dsimp [d, rowVarianceSum]; linarith))
  by_cases hZero : Matrix.permanent (activityMatrix S (diagonalActivity a z)) = 0
  · simpa only [permanentPressure, hZero, Real.log_zero, zero_div] using! rowLogPressureUpper_nonneg S a hS z
  · have hPos : 0 < Matrix.permanent (activityMatrix S (diagonalActivity a z)) :=
      lt_of_le_of_ne (permanent_nonneg _ (activityMatrix_nonneg S _ hS (diagonalActivity_nonneg a z))) (Ne.symm hZero)
    have hh := Real.log_le_log hPos hBound
    rw [Real.log_prod (fun i _ => (hd i).ne')] at hh
    exact div_le_div_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι)

theorem rowLogPressureUpper_quadratic_bound (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) :
    rowLogPressureUpper S a z ≤ averageLogRows S 1 / 2 + ‖z‖ ^ 2 + diagonalMeanSquare a := by
  have hRow (i : ι) : Real.log (1 + rowVarianceSum S i + diagonalActivity a z i) ≤
      Real.log (1 + rowVarianceSum S i) + 2 * ‖z‖ ^ 2 + 2 * ‖a i‖ ^ 2 := by
    have hd := rowVarianceSum_nonneg S hS i
    have hNorm := complex_norm_sub_square_le z (a i)
    have hFactor : 1 + rowVarianceSum S i + diagonalActivity a z i ≤
        (1 + rowVarianceSum S i) * (1 + 2 * ‖z‖ ^ 2 + 2 * ‖a i‖ ^ 2) := by
      dsimp only [diagonalActivity]
      nlinarith [mul_nonneg hd (sq_nonneg ‖z‖), mul_nonneg hd (sq_nonneg ‖a i‖)]
    have hLog := Real.log_le_log (show 0 < 1 + rowVarianceSum S i + diagonalActivity a z i by
      linarith [diagonalActivity_nonneg a z i]) hFactor
    rw [Real.log_mul (show 1 + rowVarianceSum S i ≠ 0 by linarith)
      (show 1 + 2 * ‖z‖ ^ 2 + 2 * ‖a i‖ ^ 2 ≠ 0 by positivity)] at hLog
    have hScalar := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * ‖z‖ ^ 2 + 2 * ‖a i‖ ^ 2 by positivity)
    linarith
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (∑ i, (Real.log (1 + rowVarianceSum S i) + 2 * ‖z‖ ^ 2 + 2 * ‖a i‖ ^ 2)) /
        (2 * (Fintype.card ι : ℝ)) := div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun i _ => hRow i)) (by positivity)
    _ = _ := by
      unfold averageLogRows diagonalMeanSquare
      simp only [one_pow, div_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
      field_simp <;> simp only [Finset.sum_mul, Finset.mul_sum] <;> ring

theorem uniform_permanent_pressure_quadratic_upper (S : GeneralProfileSequence)
    (hLog : HasBoundedLogRowAverage S) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n)))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n z, permanentPressure (S.S n) (a n) z ≤ K + ‖z‖ ^ 2 := by
  obtain ⟨B, hB⟩ := hLog
  obtain ⟨A, hAb⟩ := hA
  refine ⟨max (B / 2 + A) 0, le_max_right _ _, ?_⟩
  intro n z
  have hp := (permanentPressure_le_rowLogPressureUpper (S.S n) (a n) (S.nonneg n) z).trans
    (rowLogPressureUpper_quadratic_bound (S.S n) (a n) (S.nonneg n) z)
  have h₁ := hB (Set.mem_range_self n)
  have h₂ := hAb (Set.mem_range_self n)
  have h₃ := le_max_left (B / 2 + A) 0
  linarith

end EllipticLaw.Section4
