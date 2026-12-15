module

public import EllipticLaw.Appendix.StarCoefficientBounds

/-! # Appendix A.3: the nonzero symmetric matrix representing the within-pair product -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.productMatrix (P : PairLaw) : Matrix (Fin P.dim) (Fin P.dim) ℂ :=
  fun i j => ((linearCoordinateCoefficients P.U i) * (linearCoordinateCoefficients P.V j) +
    (linearCoordinateCoefficients P.U j) * (linearCoordinateCoefficients P.V i)) / 2

theorem PairLaw.productMatrix_symmetric (P : PairLaw) : P.productMatrix.IsSymm := by
  ext i j
  simp only [productMatrix, Matrix.transpose_apply, add_comm]

theorem PairLaw.productMatrix_quadratic (P : PairLaw) (x : Coordinates P.dim) :
    (∑ i, ∑ j, P.productMatrix i j * (x i : ℂ) * (x j : ℂ)) = P.U x * P.V x := by
  have hbase : (∑ i, ∑ j, linearCoordinateCoefficients P.U i * linearCoordinateCoefficients P.V j *
      (x i : ℂ) * (x j : ℂ)) = P.U x * P.V x := by
    rw [linear_eq_coordinateLinearForm P.U x, linear_eq_coordinateLinearForm P.V x]
    unfold coordinateLinearForm
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hswap : (∑ i, ∑ j, linearCoordinateCoefficients P.U j * linearCoordinateCoefficients P.V i /
      2 * (x i : ℂ) * (x j : ℂ)) =
      ∑ i, ∑ j, linearCoordinateCoefficients P.U i * linearCoordinateCoefficients P.V j /
      2 * (x i : ℂ) * (x j : ℂ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = (∑ i, ∑ j, linearCoordinateCoefficients P.U i * linearCoordinateCoefficients P.V j /
        2 * (x i : ℂ) * (x j : ℂ)) +
        (∑ i, ∑ j, linearCoordinateCoefficients P.U j * linearCoordinateCoefficients P.V i /
        2 * (x i : ℂ) * (x j : ℂ)) := by
      simp only [productMatrix, add_div, add_mul, Finset.sum_add_distrib]
    _ = (∑ i, ∑ j, linearCoordinateCoefficients P.U i * linearCoordinateCoefficients P.V j /
        2 * (x i : ℂ) * (x j : ℂ)) +
        (∑ i, ∑ j, linearCoordinateCoefficients P.U i * linearCoordinateCoefficients P.V j /
        2 * (x i : ℂ) * (x j : ℂ)) := by rw [hswap]
    _ = ∑ i, ∑ j, linearCoordinateCoefficients P.U i * linearCoordinateCoefficients P.V j *
        (x i : ℂ) * (x j : ℂ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := hbase

theorem PairLaw.productMatrix_ne_zero (P : PairLaw) : P.productMatrix ≠ 0 := by
  intro hz
  obtain ⟨x, hx⟩ := P.exists_nonzero_product
  apply hx
  rw [← P.productMatrix_quadratic x, hz]
  simp

def PairLaw.productMatrixEnergy (P : PairLaw) : ℝ :=
  ∑ i, ∑ j, ‖P.productMatrix i j‖ ^ 2

theorem PairLaw.productMatrixEnergy_pos (P : PairLaw) : 0 < P.productMatrixEnergy := by
  have hnonneg : 0 ≤ P.productMatrixEnergy := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  apply lt_of_le_of_ne hnonneg
  intro hz
  apply P.productMatrix_ne_zero
  ext i j
  have hi : (∑ k, ‖P.productMatrix i k‖ ^ 2) ≤ P.productMatrixEnergy :=
    by
      unfold productMatrixEnergy
      exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg ‖P.productMatrix k l‖)) (Finset.mem_univ i)
  have hij : ‖P.productMatrix i j‖ ^ 2 ≤ ∑ k, ‖P.productMatrix i k‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖P.productMatrix i k‖) (Finset.mem_univ j)
  have hn : ‖P.productMatrix i j‖ = 0 := by nlinarith [norm_nonneg (P.productMatrix i j)]
  exact norm_eq_zero.mp hn

theorem PairLaw.scaled_productMatrixEnergy (P : PairLaw) (β : ℂ) :
    (∑ i, ∑ j, ‖β * P.productMatrix i j‖ ^ 2) = ‖β‖ ^ 2 * P.productMatrixEnergy := by
  simp only [norm_mul, mul_pow, productMatrixEnergy, Finset.mul_sum]

end EllipticLaw
