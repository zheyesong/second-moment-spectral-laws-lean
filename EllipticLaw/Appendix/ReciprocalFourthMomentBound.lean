module

public import EllipticLaw.Appendix.EuclideanMatrixSampling
public import EllipticLaw.Appendix.DeterminantPressureComparison

/-! # The finite-size fourth-moment estimate for the actual bounded reciprocal law

All gradient, smoothness, domination and coordinate-law inputs are proved.
Only the limiting regularized expected potential remains for Lemma 3.3.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ContDiff Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem matrixCoordinateLaw_ae_norm_bounded (P : PairLaw) (D : DiagonalLaw)
    {BP BD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD) (n : ℕ) :
    ∃ B : ℝ, ∀ᵐ x ∂matrixCoordinateLaw P D n, ‖x‖ ≤ B := by
  obtain ⟨RP, hRP⟩ := euclideanBlockLaw_ae_norm_bounded P.law hP (n * n)
  obtain ⟨RD, hRD⟩ := euclideanBlockLaw_ae_norm_bounded D.law hD n
  exact euclideanProductLaw_ae_norm_bounded _ _ hRP hRD

theorem matrixCoordinateLaw_logSobolev (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD) (n : ℕ) :
    HasLogSobolev (matrixCoordinateLaw P D n) (max CP CD) := by
  obtain ⟨RP, hRP⟩ := euclideanBlockLaw_ae_norm_bounded P.law hP (n * n)
  obtain ⟨RD, hRD⟩ := euclideanBlockLaw_ae_norm_bounded D.law hD n
  exact HasLogSobolev.euclidean_product _ _ hRP hRD
    (hLP.independent_blocks _ hP (n * n)) (hLD.independent_blocks _ hD n)

theorem determinant_fourthMoment_pos_of_ae_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℂ}
    (ha : ∀ᵐ x ∂μ, f x ≠ 0) (hi : Integrable (fun x => ‖f x‖ ^ 4) μ) :
    0 < ∫ x, ‖f x‖ ^ 4 ∂μ := by
  have he := exp_log_norm_moments_ae ha 4
  have hx : Integrable (fun x => Real.exp (4 * Real.log ‖f x‖)) μ := hi.congr he.symm
  have hp := mgf_pos hx
  have hiEq : mgf (fun x => Real.log ‖f x‖) μ 4 = ∫ x, ‖f x‖ ^ 4 ∂μ := integral_congr_ae he
  rwa [hiEq] at hp

theorem reciprocal_fourthMoment_regularized_bound (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (hn : 0 < n) (S : Profile (Fin n))
    (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    {ε η : ℝ} (hε : 0 ≤ ε) (hbound : ∀ i j, S i j ≤ ε) (hη : 0 < η)
    (z : ℂ) (hz : z ≠ 0) :
    Integrable (fun w => ‖characteristicDeterminant (reciprocalMatrix P D S w) z‖ ^ 4)
      (sampleMeasure P D n) ∧
    0 < fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z ∧
    Real.log (fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z) / n ≤
      4 * (∫ w, regularizedLogDet (Matrix.scalar (Fin n) z - reciprocalMatrix P D S w) η
        ∂sampleMeasure P D n) +
        2 * max CP CD * supportForwardConstant P D * ε / η ^ 2 := by
  let μ := matrixCoordinateLaw P D n
  let L := (euclideanReciprocalMatrixLinear P D S).toContinuousLinearMap
  have hL : ContDiff ℝ 1 (fun x => L x) := L.contDiff
  obtain ⟨B, hB⟩ := matrixCoordinateLaw_ae_norm_bounded P D hP hD n
  have hLS := matrixCoordinateLaw_logSobolev P D hP hD hLP hLD n
  have hMP := euclideanMatrixSample_measurePreserving P D n
  have hf : Measurable (fun w => ‖characteristicDeterminant (reciprocalMatrix P D S w) z‖ ^ 4) :=
    ((reciprocalDeterminant_continuous P D S z).measurable.norm).pow_const 4
  have hiEuclidean : Integrable (fun x => ‖characteristicDeterminant (L x) z‖ ^ 4) μ :=
    continuous_integrable_of_ae_norm_le μ hB
      ((continuous_const.sub L.continuous).matrix_det.norm.pow 4)
  have hiActual : Integrable
      (fun w => ‖characteristicDeterminant (reciprocalMatrix P D S w) z‖ ^ 4) (sampleMeasure P D n) :=
    (hMP.integrable_comp hf.aestronglyMeasurable).mp hiEuclidean
  have hmoment : (∫ x, ‖characteristicDeterminant (L x) z‖ ^ 4 ∂μ) =
      fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z :=
    integral_comp_measurePreserving hMP hf.aestronglyMeasurable
  have hpositive := determinant_fourthMoment_pos_of_ae_ne_zero (sampleMeasure P D n)
    (determinant_log_integrability_off_zero P D S hsym hz).1 hiActual
  have hinput : ∀ᵐ x ∂μ, ∀ h : Coordinates (matrixEuclideanDimension P D n),
      matrixFrobeniusSq (fderiv ℝ (fun y => L y) x h) ≤
        (2 * supportForwardConstant P D) * ε * ‖h‖ ^ 2 := by
    apply ae_of_all
    intro x h
    rw [L.fderiv]
    exact euclideanReciprocalMatrix_energy P D S hS hε hbound h
  have hp : 0 < ∫ x, ‖characteristicDeterminant (L x) z‖ ^ 4 ∂μ := by
    rw [hmoment]
    exact hpositive
  have hh := matrix_regularized_fourthMoment_bound_of_input hn μ hB hLS
    (mul_nonneg (by norm_num) (supportForwardConstant_pos P D).le) hε hη hL z hinput hp
  have hRm : Measurable (fun w => regularizedLogDet
      (Matrix.scalar (Fin n) z - reciprocalMatrix P D S w) η) :=
    (contDiff_regularizedLogDet (ι := Fin n) 1 hη).continuous.measurable.comp
      (continuous_const.sub (reciprocalMatrix_continuous P D S)).measurable
  have hRmean : (∫ x, regularizedLogDet (Matrix.scalar (Fin n) z - L x) η ∂μ) =
      ∫ w, regularizedLogDet (Matrix.scalar (Fin n) z - reciprocalMatrix P D S w) η
        ∂sampleMeasure P D n := integral_comp_measurePreserving hMP hRm.aestronglyMeasurable
  rw [hmoment, hRmean] at hh
  refine ⟨hiActual, hpositive, ?_⟩
  convert hh using 1
  ring

end EllipticLaw
