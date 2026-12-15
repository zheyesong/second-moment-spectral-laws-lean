module

public import EllipticLaw.Appendix.HermitianResolvent

/-! # Entry, row, and column bounds from the Euclidean matrix operator norm -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def matrixEuclideanColumn (A : Matrix ι ι ℂ) (j : ι) : EuclideanSpace ℂ ι :=
  (EuclideanSpace.equiv ι ℂ).symm (A.col j)

theorem matrix_column_norm_le_operator (A : Matrix ι ι ℂ) (j : ι) :
    ‖matrixEuclideanColumn A j‖ ≤ ‖A‖ := by
  have hh := A.l2_opNorm_mulVec (EuclideanSpace.single j (1:ℂ))
  simpa only [matrixEuclideanColumn,EuclideanSpace.single,PiLp.ofLp_single,Matrix.mulVec_single_one,
    PiLp.norm_single,norm_one,mul_one] using hh

theorem matrix_entry_norm_le_operator (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  have hh := PiLp.norm_apply_le (matrixEuclideanColumn A j) i
  exact hh.trans (matrix_column_norm_le_operator A j)

theorem matrix_column_square_sum_le_operator (A : Matrix ι ι ℂ) (j : ι) :
    (∑ i, ‖A i j‖^2) ≤ ‖A‖^2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (matrix_column_norm_le_operator A j) 2
  rw [EuclideanSpace.norm_sq_eq] at hh
  exact hh

theorem matrix_row_square_sum_le_operator (A : Matrix ι ι ℂ) (i : ι) :
    (∑ j, ‖A i j‖^2) ≤ ‖A‖^2 := by
  have hh := matrix_column_square_sum_le_operator Aᴴ i
  simpa only [Matrix.conjTranspose_apply,norm_star,Matrix.l2_opNorm_conjTranspose] using hh

theorem hermitianResolvent_entry_bound (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i j : ι) : ‖hermitianResolvent H ξ i j‖ ≤ 1/ξ.im :=
  (matrix_entry_norm_le_operator _ i j).trans (hermitianResolvent_norm_le H hH hξ)

theorem hermitianResolvent_column_square_sum (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (j : ι) :
    (∑ i, ‖hermitianResolvent H ξ i j‖^2) ≤ 1/ξ.im^2 := by
  have hh := (matrix_column_square_sum_le_operator (hermitianResolvent H ξ) j).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hermitianResolvent_norm_le H hH hξ) 2)
  simpa only [div_pow,one_pow] using hh

theorem hermitianResolvent_row_square_sum (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : ι) :
    (∑ j, ‖hermitianResolvent H ξ i j‖^2) ≤ 1/ξ.im^2 := by
  have hh := (matrix_row_square_sum_le_operator (hermitianResolvent H ξ) i).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hermitianResolvent_norm_le H hH hξ) 2)
  simpa only [div_pow,one_pow] using hh

end EllipticLaw
