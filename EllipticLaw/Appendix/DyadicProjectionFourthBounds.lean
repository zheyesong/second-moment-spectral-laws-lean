module

public import EllipticLaw.Appendix.DyadicProjectionPieces

/-! # Summable fourth-power Fourier bounds for dyadic projection pieces -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem dyadic_inverse_cube_power (j : ℕ) :
    (1 / 8 : ℝ) ^ j = 1 / ((2 : ℝ) ^ j) ^ 3 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    simp only [pow_succ, pow_zero]
    rw [ih]
    field_simp
    <;> ring

theorem dyadic_projection_fourth_bounds {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, n ≤ 3 →
      ∀ (μ : Measure (Fin (n + 1) → ℝ)) [IsProbabilityMeasure μ],
      μ ≤ (D : ℝ≥0∞) • volume → Integrable realCoordinateSquareSum μ →
      (∫ x, realCoordinateSquareSum x ∂μ) ≤ M →
      ∀ (l : Fin (n + 1) → ℝ), realRowEnergy l = 1 → ∀ j : ℕ,
      ∀ r : ℝ, 0 < r →
      (∫ t in Set.Icc (-r) r, ‖charFun (dyadicProjectionPiece μ l j) t‖ ^ 4) ≤ K * (1 / 8 : ℝ) ^ j := by
  let C := 2 * Real.pi * Real.exp (1 / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let K := 1024 * C * (D : ℝ) * (M + 1) ^ 3
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM1 : 1 ≤ (M + 1) ^ 3 := by nlinarith [sq_nonneg M, mul_nonneg hM (sq_nonneg M)]
  have hM3 : M ^ 3 ≤ (M + 1) ^ 3 := pow_le_pow_left₀ hM (by linarith) 3
  refine ⟨K, hK, ?_⟩
  intro n hn μ _ hd hi hm l hl j r hr
  have hh := characteristic_fourth_window_density_bound (dyadicProjectionPiece μ l j)
    (dyadicProjectionPiece_density hn μ hd l hl j) hr
  change (∫ t in Set.Icc (-r) r, ‖charFun (dyadicProjectionPiece μ l j) t‖ ^ 4) ≤
    C * (dyadicProjectionDensity D j : ℝ) * (dyadicProjectionPiece μ l j).real Set.univ ^ 3 at hh
  cases j with
  | zero =>
    simp only [pow_zero, mul_one]
    have hb := pow_le_pow_left₀ (measureReal_nonneg (μ := dyadicProjectionPiece μ l 0))
      (dyadicProjectionPiece_mass_le_one μ l 0) 3
    have hc : C * (dyadicProjectionDensity D 0 : ℝ) = 16 * C * (D : ℝ) := by
      rw [dyadicProjectionDensity_coe]
      norm_num
      ring
    apply hh.trans
    rw [hc]
    have hh1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 16 * C * (D : ℝ) by positivity)
    have hh2 := mul_le_mul_of_nonneg_left hM1 (show 0 ≤ 1024 * C * (D : ℝ) by positivity)
    dsimp [K]
    nlinarith
  | succ j =>
    have hb := pow_le_pow_left₀ (measureReal_nonneg (μ := dyadicProjectionPiece μ l (j + 1)))
      (dyadicProjectionPiece_tail_mass μ hi hm l j) 3
    apply hh.trans
    calc
      _ ≤ C * (dyadicProjectionDensity D (j + 1) : ℝ) * (M / ((2 : ℝ) ^ j) ^ 2) ^ 3 :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (128 * C * (D : ℝ) * M ^ 3) / ((2 : ℝ) ^ j) ^ 3 := by
        rw [dyadicProjectionDensity_coe, pow_succ]
        field_simp
        <;> ring
      _ ≤ (128 * C * (D : ℝ) * (M + 1) ^ 3) / ((2 : ℝ) ^ j) ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hM3 (by positivity)
      _ = K * (1 / 8 : ℝ) ^ (j + 1) := by
        rw [dyadic_inverse_cube_power, pow_succ]
        dsimp [K]
        field_simp
        <;> ring

end EllipticLaw
