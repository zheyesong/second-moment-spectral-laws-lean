module

public import EllipticLaw.Appendix.DiagonalQuadraticForm

/-! # Appendix A.3: uniform scalar sections of diagonal quadratic forms -/

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem diagonal_quadratic_section_bound {n : ℕ} (hn : n ≤ 3)
    (h l : Fin (n + 1) → ℂ) (c : ℂ) (henergy : coefficientEnergy h + coefficientEnergy l = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ i : Fin (n + 1), ∀ x : Fin n → ℝ,
      volume {t : ℝ | t ∈ Set.Icc (-δ⁻¹) δ⁻¹ ∧
        ‖diagonalQuadraticForm h l c (i.insertNth t x)‖ ≤ δ ^ 12} ≤ ENNReal.ofReal (32 * δ ^ 5) := by
  obtain ⟨i, hi⟩ := exists_large_diagonal_quadratic_coefficient hn h l henergy
  refine ⟨i, ?_⟩
  by_cases hlarge : δ / 16 ≤ ‖h i‖
  · have ha0 : 0 < ‖h i‖ := (div_pos hδ (by norm_num : (0 : ℝ) < 16)).trans_le hlarge
    have ha : h i ≠ 0 := norm_pos_iff.mp ha0
    have hratio : δ ^ 12 / ‖h i‖ ≤ 16 * δ ^ 10 := by
      have hh := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ 16 * δ ^ 11 by positivity)
      have h11 : δ ^ 11 ≤ δ ^ 10 := by
        simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hδ1 (pow_nonneg hδ.le 10)
      apply (div_le_iff₀ ha0).mpr
      have hstep : δ ^ 12 ≤ (16 * δ ^ 11) * ‖h i‖ := by nlinarith
      exact hstep.trans (mul_le_mul_of_nonneg_right (by nlinarith : 16 * δ ^ 11 ≤ 16 * δ ^ 10) ha0.le)
    have hr : Real.sqrt (δ ^ 12 / ‖h i‖) ≤ 4 * δ ^ 5 := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith [hratio]
    intro x
    simp_rw [diagonalQuadraticForm_insertNth]
    calc
      _ ≤ volume {t : ℝ | ‖h i * (t : ℂ) ^ 2 + l i * (t : ℂ) +
          diagonalQuadraticForm (fun k => h (i.succAbove k)) (fun k => l (i.succAbove k)) c x‖ ≤ δ ^ 12} :=
        measure_mono (fun t ht => ht.2)
      _ ≤ ENNReal.ofReal (4 * Real.sqrt (δ ^ 12 / ‖h i‖)) :=
        quadratic_sublevel_volume_le (h i) (l i) _ ha (by positivity)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [pow_nonneg hδ.le 5])
  · have hsmall : ‖h i‖ < δ / 16 := lt_of_not_ge hlarge
    have hli : (1 : ℝ) / 4 ≤ ‖l i‖ := by
      rcases hi with hh | hh
      · exfalso
        linarith
      · exact hh
    have hRa : 2 * δ⁻¹ * ‖h i‖ ≤ 1 / 8 := by
      calc
        _ ≤ 2 * δ⁻¹ * (δ / 16) := mul_le_mul_of_nonneg_left hsmall.le (by positivity)
        _ = _ := by field_simp [hδ.ne']; ring
    have hslope : (1 : ℝ) / 8 ≤ ‖l i‖ - 2 * δ⁻¹ * ‖h i‖ := by linarith
    have hp : δ ^ 12 ≤ δ ^ 5 := by
      have h7 : δ ^ 7 ≤ 1 := pow_le_one₀ hδ.le hδ1
      simpa only [← pow_add, show 7 + 5 = 12 by decide, one_mul] using
        mul_le_mul_of_nonneg_right h7 (pow_nonneg hδ.le 5)
    intro x
    simp_rw [diagonalQuadraticForm_insertNth]
    have hh := quadratic_interval_sublevel_volume_le (h i) (l i)
      (diagonalQuadraticForm (fun k => h (i.succAbove k)) (fun k => l (i.succAbove k)) c x)
      (by norm_num : (0 : ℝ) < 1 / 8) hslope (s := δ ^ 12)
    have hc : 4 * δ ^ 12 / (1 / 8 : ℝ) = 32 * δ ^ 12 := by ring
    rw [hc] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (by nlinarith))

end EllipticLaw
