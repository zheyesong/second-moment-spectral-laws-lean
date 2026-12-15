module

public import EllipticLaw.Appendix.Star

/-! # Appendix A.3: exact row-column expansion at a star -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

set_option backward.isDefEq.respectTransparency false

theorem vector_sum_single_basis (r : ι → R) : r = ∑ j, r j • Pi.single j (1 : R) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem determinant_row_basis_expansion (A : Matrix ι ι R) (a : ι) :
    A.det = ∑ j, A a j * (A.updateRow a (Pi.single j 1)).det := by
  have he := vector_sum_single_basis (A a)
  calc
    A.det = (A.updateRow a (∑ j, A a j • Pi.single j 1)).det := by rw [← he, Matrix.updateRow_eq_self]
    _ = ∑ j, (A.updateRow a (A a j • Pi.single j 1)).det :=
      (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).map_update_sum Finset.univ a
        (fun j => A a j • Pi.single j 1) A
    _ = _ := by simp only [Matrix.det_updateRow_smul]

theorem determinant_col_basis_expansion (A : Matrix ι ι R) (a : ι) :
    A.det = ∑ k, A k a * (A.updateCol a (Pi.single k 1)).det := by
  have h := determinant_row_basis_expansion A.transpose a
  rw [Matrix.det_transpose] at h
  calc
    A.det = ∑ k, A.transpose a k * (A.transpose.updateRow a (Pi.single k 1)).det := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Matrix.transpose_apply]
      congr 1
      rw [← Matrix.det_transpose, Matrix.updateRow_transpose, Matrix.transpose_transpose]

def starBasisMatrix (A : Matrix ι ι R) (a j k : ι) : Matrix ι ι R :=
  (A.updateRow a (Pi.single j 1)).updateCol a (Pi.single k 1)

def starBilinearCoefficient (A : Matrix ι ι R) (a j k : ι) : R := (starBasisMatrix A a j k).det

omit [Fintype ι] in
theorem starBasisMatrix_offStar_congr (A B : Matrix ι ι R) (a j k : ι)
    (hAB : ∀ i l, i ≠ a → l ≠ a → A i l = B i l) : starBasisMatrix A a j k = starBasisMatrix B a j k := by
  ext i l
  by_cases hi : i = a <;> by_cases hl : l = a
  · subst i
    subst l
    simp [starBasisMatrix]
  · subst i
    simp [starBasisMatrix, hl]
  · subst l
    simp [starBasisMatrix]
  · simp [starBasisMatrix, hi, hl, hAB i l hi hl]

theorem starBilinearCoefficient_offStar_congr (A B : Matrix ι ι R) (a j k : ι)
    (hAB : ∀ i l, i ≠ a → l ≠ a → A i l = B i l) :
    starBilinearCoefficient A a j k = starBilinearCoefficient B a j k :=
  congrArg Matrix.det (starBasisMatrix_offStar_congr A B a j k hAB)

theorem starBilinearCoefficient_diag_off_zero (A : Matrix ι ι R) (a k : ι) (hk : k ≠ a) :
    starBilinearCoefficient A a a k = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero a
  intro l
  by_cases hl : l = a
  · subst l
    simp [starBasisMatrix, hk]
  · simp [starBasisMatrix, hl]

theorem determinant_star_double_expansion (A : Matrix ι ι R) (a : ι) :
    A.det = ∑ j, ∑ k, A a j * (if k = a then (if j = a then 1 else 0) else A k a) *
      starBilinearCoefficient A a j k := by
  rw [determinant_row_basis_expansion A a]
  apply Finset.sum_congr rfl
  intro j _
  rw [determinant_col_basis_expansion (A.updateRow a (Pi.single j 1)) a, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_assoc]
  congr 2
  · by_cases hk : k = a
    · subst k
      simp [Pi.single_apply, eq_comm]
    · simp [Matrix.updateRow, hk]

end EllipticLaw
