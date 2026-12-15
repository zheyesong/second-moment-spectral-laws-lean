module

public import EllipticLaw.Section5.ESDRadialNecessity

/-! # A uniformly bounded diagonal field has bounded normalized square mean -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem bounded_diagonal_mean_square
    (a : (n : ℕ) → Fin (n + 1) → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ n i, ‖a n i‖ ≤ A) : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))) := by
  refine ⟨A ^ 2, ?_⟩
  rintro x ⟨n, rfl⟩
  unfold diagonalMeanSquare
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (Fin (n + 1)))).mpr
  calc
    _ ≤ ∑ _i : Fin (n + 1), A ^ 2 := Finset.sum_le_sum (fun i _ => by
      nlinarith [norm_nonneg (a n i), ha n i])
    _ = _ := by simp [mul_comm]

end EllipticLaw.Section5
