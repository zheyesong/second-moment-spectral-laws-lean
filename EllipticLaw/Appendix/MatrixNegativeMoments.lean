module

public import EllipticLaw.Appendix.NormalizedMatrixRows

/-! # Appendix A.3: the Frobenius-normalized matrix inverse-moment bound -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem normalized_matrix_negativeMoment_bound {ι : Type*} [Fintype ι] {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (A : ι → Fin d → ℂ) (hA : 0 < matrixRowEnergy A) {b K : ℝ} (hb : 0 ≤ b) (hK : 1 ≤ K)
    (hproj : ∀ l : Fin d → ℂ, coefficientEnergy l = 1 →
      (∀ᵐ x ∂μ, coordinateLinearForm l (fun i => x i) ≠ 0) ∧
      Integrable (fun x => ‖coordinateLinearForm l (fun i => x i)‖ ^ (-b)) μ ∧
      (∫ x, ‖coordinateLinearForm l (fun i => x i)‖ ^ (-b) ∂μ) ≤ K) :
    Integrable (fun x => (matrixCoordinateSquareSum A x / matrixRowEnergy A) ^ (-b / 2)) μ ∧
      (∫ x, (matrixCoordinateSquareSum A x / matrixRowEnergy A) ^ (-b / 2) ∂μ) ≤ K := by
  let w : ι → ℝ := fun i => coefficientEnergy (A i) / matrixRowEnergy A
  let f : ι → Coordinates d → ℂ := fun i x =>
    coordinateLinearForm (normalizedLinearCoefficients (A i)) (fun j => x j)
  have hw : ∀ i, 0 ≤ w i := fun i => div_nonneg (coefficientEnergy_nonneg _) hA.le
  have hw1 : ∑ i, w i = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact div_self hA.ne'
  have hi : ∀ i, w i ≠ 0 → 0 < coefficientEnergy (A i) := by
    intro i hh
    have hn : coefficientEnergy (A i) ≠ 0 := fun hz => hh (by simp [w, hz])
    exact lt_of_le_of_ne (coefficientEnergy_nonneg _) (Ne.symm hn)
  have hp : ∀ i, w i ≠ 0 →
      (∀ᵐ x ∂μ, f i x ≠ 0) ∧ Integrable (fun x => ‖f i x‖ ^ (-b)) μ ∧
        (∫ x, ‖f i x‖ ^ (-b) ∂μ) ≤ K := by
    intro i hh
    exact hproj _ (normalizedLinearCoefficients_energy (A i) (hi i hh))
  have hh := weighted_norm_negativeMoment_bound_on_support μ w hw hw1 f
    (fun i => by dsimp [f]; unfold coordinateLinearForm; fun_prop)
    (fun i hi => (hp i hi).1) hb hK
    (fun i hi => (hp i hi).2.1) (fun i hi => (hp i hi).2.2)
  have he : (fun x => (∑ i, w i * ‖f i x‖ ^ 2) ^ (-b / 2)) =
      (fun x => (matrixCoordinateSquareSum A x / matrixRowEnergy A) ^ (-b / 2)) := by
    funext x
    rw [show (∑ i, w i * ‖f i x‖ ^ 2) = matrixCoordinateSquareSum A x / matrixRowEnergy A from
      normalized_matrix_rows_identity A x]
  rw [he] at hh
  exact hh

theorem matrix_negativeMoment_bound {ι : Type*} [Fintype ι] {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (A : ι → Fin d → ℂ) (hA : 0 < matrixRowEnergy A) {b K : ℝ} (hb : 0 ≤ b) (hK : 1 ≤ K)
    (hproj : ∀ l : Fin d → ℂ, coefficientEnergy l = 1 →
      (∀ᵐ x ∂μ, coordinateLinearForm l (fun i => x i) ≠ 0) ∧
      Integrable (fun x => ‖coordinateLinearForm l (fun i => x i)‖ ^ (-b)) μ ∧
      (∫ x, ‖coordinateLinearForm l (fun i => x i)‖ ^ (-b) ∂μ) ≤ K) :
    Integrable (fun x => matrixCoordinateSquareSum A x ^ (-b / 2)) μ ∧
      (∫ x, matrixCoordinateSquareSum A x ^ (-b / 2) ∂μ) ≤ K * matrixRowEnergy A ^ (-b / 2) := by
  obtain ⟨hi, hbound⟩ := normalized_matrix_negativeMoment_bound μ A hA hb hK hproj
  have hp : 0 < matrixRowEnergy A ^ (-b / 2) := Real.rpow_pos_of_pos hA _
  have he : (fun x => matrixCoordinateSquareSum A x ^ (-b / 2)) =
      (fun x => matrixRowEnergy A ^ (-b / 2) *
        (matrixCoordinateSquareSum A x / matrixRowEnergy A) ^ (-b / 2)) := by
    funext x
    rw [Real.div_rpow (matrixCoordinateSquareSum_nonneg A x) hA.le]
    field_simp
  rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ matrixRowEnergy A ^ (-b / 2) * K := mul_le_mul_of_nonneg_left hbound hp.le
    _ = _ := mul_comm _ _

theorem PairLaw.matrix_negativeThirdMoment (P : PairLaw) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type} [Fintype ι] (A : ι → Fin P.dim → ℂ),
      0 < matrixRowEnergy A →
      Integrable (fun x => matrixCoordinateSquareSum A x ^ (-(1 / 3 : ℝ) / 2)) P.law ∧
      (∫ x, matrixCoordinateSquareSum A x ^ (-(1 / 3 : ℝ) / 2) ∂P.law) ≤
        K * matrixRowEnergy A ^ (-(1 / 3 : ℝ) / 2) := by
  obtain ⟨K, hK, hh⟩ := P.projection_negativeThirdMoment
  exact ⟨K, hK, fun A hA => matrix_negativeMoment_bound P.law A hA (by norm_num) hK hh⟩

end EllipticLaw
