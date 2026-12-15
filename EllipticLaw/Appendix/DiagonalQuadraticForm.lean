module

public import EllipticLaw.Appendix.CoordinateFiberVolume
public import EllipticLaw.Appendix.LargeLinearCoefficient

/-! # Appendix A.3: diagonal quadratic forms and their large scalar coefficients -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def diagonalQuadraticForm {n : ℕ} (h l : Fin n → ℂ) (c : ℂ) (x : Fin n → ℝ) : ℂ :=
  (∑ i, (h i * (x i : ℂ) ^ 2 + l i * (x i : ℂ))) + c

theorem diagonalQuadraticForm_measurable {n : ℕ} (h l : Fin n → ℂ) (c : ℂ) :
    Measurable (diagonalQuadraticForm h l c) := by
  unfold diagonalQuadraticForm
  fun_prop

theorem diagonalQuadraticForm_insertNth {n : ℕ} (h l : Fin (n + 1) → ℂ) (c : ℂ)
    (i : Fin (n + 1)) (t : ℝ) (x : Fin n → ℝ) :
    diagonalQuadraticForm h l c (i.insertNth t x) = h i * (t : ℂ) ^ 2 + l i * (t : ℂ) +
      diagonalQuadraticForm (fun k => h (i.succAbove k)) (fun k => l (i.succAbove k)) c x := by
  unfold diagonalQuadraticForm
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

theorem exists_large_diagonal_quadratic_coefficient {n : ℕ} (hn : n ≤ 3)
    (h l : Fin (n + 1) → ℂ) (henergy : coefficientEnergy h + coefficientEnergy l = 1) :
    ∃ i, (1 : ℝ) / 4 ≤ ‖h i‖ ∨ (1 : ℝ) / 4 ≤ ‖l i‖ := by
  by_contra hno
  push Not at hno
  have hs (i : Fin (n + 1)) : ‖h i‖ ^ 2 + ‖l i‖ ^ 2 ≤ (1 : ℝ) / 8 := by
    have hh : ‖h i‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (hno i).1.le
    have hl : ‖l i‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (hno i).2.le
    norm_num at hh hl
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  have he : coefficientEnergy h + coefficientEnergy l ≤ ((n : ℝ) + 1) / 8 := by
    simpa only [Finset.sum_add_distrib, coefficientEnergy, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one_div] using hsum
  rw [henergy] at he
  have hnR : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  linarith

end EllipticLaw
