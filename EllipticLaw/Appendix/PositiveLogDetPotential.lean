module

public import EllipticLaw.Appendix.RegularizedLogDetUpper
public import EllipticLaw.Appendix.LocalDeterminantConcentration

/-! # Positive normalized log determinants are controlled by normalized Frobenius energy -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem complex_norm_sub_square_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hh := norm_sub_le a b
  have hn : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hh 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

omit [DecidableEq ι] in
theorem matrixFrobeniusSq_sub_le (A B : Matrix ι ι ℂ) :
    matrixFrobeniusSq (A - B) ≤ 2 * matrixFrobeniusSq A + 2 * matrixFrobeniusSq B := by
  unfold matrixFrobeniusSq
  calc
    _ ≤ ∑ i, ∑ j, (2 * ‖A i j‖ ^ 2 + 2 * ‖B i j‖ ^ 2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => complex_norm_sub_square_le _ _))
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem matrixFrobeniusSq_scalar (z : ℂ) :
    matrixFrobeniusSq (Matrix.scalar ι z) = Fintype.card ι * ‖z‖ ^ 2 := by
  simp only [matrixFrobeniusSq, Matrix.scalar_apply, Matrix.diagonal_apply]
  simp_rw [apply_ite (fun w : ℂ => ‖w‖ ^ 2)]
  simp

theorem matrixFrobeniusSq_characteristic_shift_le (A : Matrix ι ι ℂ) (z : ℂ) :
    matrixFrobeniusSq (Matrix.scalar ι z - A) ≤
      2 * Fintype.card ι * ‖z‖ ^ 2 + 2 * matrixFrobeniusSq A := by
  exact (matrixFrobeniusSq_sub_le _ _).trans_eq (by rw [matrixFrobeniusSq_scalar]; ring)

theorem positive_normalizedLogDet_square_le [Nonempty ι] (A : Matrix ι ι ℂ) (z : ℂ) :
    max 0 (normalizedLogDet A z) ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * matrixFrobeniusSq A / Fintype.card ι := by
  have hh := positive_normalized_log_det_square_le (Matrix.scalar ι z - A)
  change max 0 (normalizedLogDet A z) ^ 2 ≤ _ at hh
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact hh.trans ((div_le_div_of_nonneg_right (matrixFrobeniusSq_characteristic_shift_le A z) hn.le).trans_eq (by
    field_simp))

theorem positive_normalizedLogDet_square_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Nonempty ι] (X : Ω → Matrix ι ι ℂ)
    (hX : Measurable X) (hF : Integrable (fun ω => matrixFrobeniusSq (X ω)) μ) (z : ℂ) :
    Integrable (fun ω => max 0 (normalizedLogDet (X ω) z) ^ 2) μ := by
  have hm : Measurable (fun ω => max 0 (normalizedLogDet (X ω) z) ^ 2) := by
    have hp : Measurable (fun ω => (X ω, z)) := hX.prodMk measurable_const
    have hh := (normalizedLogDet_joint_measurable (ι := ι)).comp hp
    simpa only [Function.comp_def] using! (measurable_const.max hh).pow_const 2
  apply ((integrable_const (2 * ‖z‖ ^ 2)).add ((hF.const_mul 2).div_const _)).mono_nonneg
    hm.aestronglyMeasurable (ae_of_all _ (fun _ => sq_nonneg _))
  exact ae_of_all _ (fun ω => positive_normalizedLogDet_square_le (X ω) z)

theorem expected_positive_normalizedLogDet_square_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Nonempty ι] (X : Ω → Matrix ι ι ℂ)
    (hX : Measurable X) (hF : Integrable (fun ω => matrixFrobeniusSq (X ω)) μ) (z : ℂ) :
    (∫ ω, max 0 (normalizedLogDet (X ω) z) ^ 2 ∂μ) ≤
      2 * ‖z‖ ^ 2 + 2 * (∫ ω, matrixFrobeniusSq (X ω) ∂μ) / Fintype.card ι := by
  have hh := integral_mono (positive_normalizedLogDet_square_integrable μ X hX hF z)
    ((integrable_const (2 * ‖z‖ ^ 2)).add ((hF.const_mul 2).div_const _))
    (fun ω => positive_normalizedLogDet_square_le (X ω) z)
  change (∫ ω, max 0 (normalizedLogDet (X ω) z) ^ 2 ∂μ) ≤
    ∫ ω, 2 * ‖z‖ ^ 2 + 2 * matrixFrobeniusSq (X ω) / Fintype.card ι ∂μ at hh
  rw [integral_add (integrable_const _) ((hF.const_mul 2).div_const _),
    integral_const, probReal_univ, one_smul, integral_div, integral_const_mul] at hh
  exact hh

theorem reciprocalMatrix_expected_positive_log_square_le (P : PairLaw) (D : DiagonalLaw)
    {n : ℕ} (hn : 0 < n) (S : Profile (Fin n)) (hS : SymmetricStochastic S) (z : ℂ) :
    (∫ x, max 0 (normalizedLogDet (reciprocalMatrix P D S x) z) ^ 2 ∂sampleMeasure P D n) ≤
      2 * ‖z‖ ^ 2 + 2 := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hh := expected_positive_normalizedLogDet_square_le (sampleMeasure P D n)
    (reciprocalMatrix P D S) (reciprocalMatrix_continuous P D S).measurable
    (reciprocalMatrix_frobeniusSq_integrable P D S hS.nonneg) z
  rw [reciprocalMatrix_expected_frobeniusSq P D S hS, Fintype.card_fin] at hh
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [mul_div_cancel_right₀ 2 hn'] using! hh

end EllipticLaw
