module

public import EllipticLaw.Appendix.CoordinateCubeTails
public import EllipticLaw.Appendix.FiniteCoefficientBounds

/-! # Appendix A.3: a unit coefficient vector in dimension at most four has a large coordinate -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exists_large_linear_coefficient {n : ℕ} (hn : n ≤ 3) (a : Fin (n + 1) → ℂ)
    (ha : coefficientEnergy a = 1) : ∃ i, (1 : ℝ) / 2 ≤ ‖a i‖ := by
  by_contra h
  push Not at h
  have hs (i : Fin (n + 1)) : ‖a i‖ ^ 2 < (1 : ℝ) / 4 := by
    have hh : ‖a i‖ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr (h i)
    norm_num at hh
    exact hh
  have hsum : (∑ i, ‖a i‖ ^ 2) < ∑ _ : Fin (n + 1), (1 : ℝ) / 4 :=
    Finset.sum_lt_sum (fun i _ => (hs i).le) ⟨0, Finset.mem_univ _, hs 0⟩
  change coefficientEnergy a < _ at hsum
  rw [ha] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum
  have hnR : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  linarith

end EllipticLaw
