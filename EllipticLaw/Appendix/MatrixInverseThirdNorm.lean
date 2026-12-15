module

public import EllipticLaw.Appendix.ConcatenatedDifferenceThirdMoments
public import EllipticLaw.Appendix.MatrixFrobeniusMoment

/-! # Appendix (A.4) in Euclidean-image and Frobenius-norm notation -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def coordinateMatrixImage {η : Type*} [Fintype η] {d : ℕ}
    (A : η → Fin d → ℂ) (x : Coordinates d) : EuclideanSpace ℂ η :=
  WithLp.toLp 2 (fun i => coordinateLinearForm (A i) (fun j => x j))

theorem coordinateMatrixImage_norm_sq {η : Type*} [Fintype η] {d : ℕ}
    (A : η → Fin d → ℂ) (x : Coordinates d) :
    ‖coordinateMatrixImage A x‖ ^ 2 = matrixCoordinateSquareSum A x := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem coordinateMatrixImage_negativeThird {η : Type*} [Fintype η] {d : ℕ}
    (A : η → Fin d → ℂ) (x : Coordinates d) :
    ‖coordinateMatrixImage A x‖ ^ (-(1 / 3 : ℝ)) =
      matrixCoordinateSquareSum A x ^ (-(1 / 6 : ℝ)) := by
  rw [← coordinateMatrixImage_norm_sq, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]
  norm_num

theorem matrixRowEnergy_eq_frobeniusSq {η : Type*} [Fintype η] {d : ℕ}
    (A : η → Fin d → ℂ) : matrixRowEnergy A = matrixFrobeniusSq A := rfl

theorem matrixRowEnergy_pos_of_ne_zero {η : Type*} [Fintype η] {d : ℕ}
    (A : η → Fin d → ℂ) (hA : A ≠ 0) : 0 < matrixRowEnergy A := by
  by_contra hh
  have he : matrixRowEnergy A = 0 := le_antisymm (le_of_not_gt hh) (matrixRowEnergy_nonneg A)
  have hrows : ∀ i, coefficientEnergy (A i) = 0 := by
    intro i
    have hi := Finset.single_le_sum (fun j _ => coefficientEnergy_nonneg (A j)) (Finset.mem_univ i)
    change coefficientEnergy (A i) ≤ matrixRowEnergy A at hi
    rw [he] at hi
    exact le_antisymm hi (coefficientEnergy_nonneg _)
  apply hA
  funext i
  exact (coefficientEnergy_eq_zero_iff (A i)).mp (hrows i)

theorem sqrt_frobenius_negativeThird {η : Type*} [Fintype η] {d : ℕ}
    (A : η → Fin d → ℂ) :
    (Real.sqrt (matrixFrobeniusSq A)) ^ (-(1 / 3 : ℝ)) = matrixRowEnergy A ^ (-(1 / 6 : ℝ)) := by
  rw [matrixRowEnergy_eq_frobeniusSq, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (matrixFrobeniusSq_nonneg A)]
  norm_num

theorem concatenated_matrix_inverse_third_bound {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
      (∀ i, 0 < d i) → (∀ i, d i ≤ 4) →
      ∀ (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≤ (D : ℝ≥0∞) • volume) →
      (∀ i, MemLp (fun x : Coordinates (d i) => x) 2 (ν i)) →
      (∀ i, (∫ x : Coordinates (d i), ‖x‖ ^ 2 ∂(ν i)) ≤ M) →
      ∀ {η : Type} [Fintype η] (A : η → Fin (blockCoordinateCount d) → ℂ), A ≠ 0 →
        Integrable (fun x => ‖coordinateMatrixImage A x‖ ^ (-(1 / 3 : ℝ))) (concatenatedCoordinateLaw d ν) ∧
        (∫ x, ‖coordinateMatrixImage A x‖ ^ (-(1 / 3 : ℝ)) ∂(concatenatedCoordinateLaw d ν)) ≤
          K * (Real.sqrt (matrixFrobeniusSq A)) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨K, hK, hh⟩ := concatenated_matrix_negativeThirdMoment (D := D) hM
  refine ⟨K, hK, ?_⟩
  intro ι _ d hd hd4 ν _ hD hMem hMoment η _ A hA
  simpa only [coordinateMatrixImage_negativeThird, sqrt_frobenius_negativeThird] using
    hh d hd hd4 ν hD hMem hMoment A (matrixRowEnergy_pos_of_ne_zero A hA)

theorem concatenated_difference_matrix_inverse_third_bound {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
      (∀ i, 0 < d i) → (∀ i, d i ≤ 4) →
      ∀ (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≤ (D : ℝ≥0∞) • volume) →
      (∀ i, MemLp (fun x : Coordinates (d i) => x) 2 (ν i)) →
      (∀ i, (∫ x : Coordinates (d i), ‖x‖ ^ 2 ∂(ν i)) ≤ M) →
      ∀ {η : Type} [Fintype η] (A : η → Fin (blockCoordinateCount d) → ℂ), A ≠ 0 →
        Integrable (fun x => ‖coordinateMatrixImage A x‖ ^ (-(1 / 3 : ℝ)))
          (concatenatedCoordinateLaw d (fun i => coordinateDifferenceLaw (ν i))) ∧
        (∫ x, ‖coordinateMatrixImage A x‖ ^ (-(1 / 3 : ℝ))
          ∂(concatenatedCoordinateLaw d (fun i => coordinateDifferenceLaw (ν i)))) ≤
          K * (Real.sqrt (matrixFrobeniusSq A)) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨K, hK, hh⟩ := concatenated_difference_matrix_negativeThirdMoment (D := D) hM
  refine ⟨K, hK, ?_⟩
  intro ι _ d hd hd4 ν _ hD hMem hMoment η _ A hA
  simpa only [coordinateMatrixImage_negativeThird, sqrt_frobenius_negativeThird] using
    hh d hd hd4 ν hD hMem hMoment A (matrixRowEnergy_pos_of_ne_zero A hA)

end EllipticLaw
