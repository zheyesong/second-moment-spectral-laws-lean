module

public import EllipticLaw.Appendix.ReciprocalFourthMomentBound

/-! # The finite fourth-moment estimate including zero determinant moments

A positive moment admits the logarithmic estimate. The exponential form holds
for every shift, including shifts at which the determinant is identically zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ContDiff Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem reciprocal_fourthMoment_integrable_bounded (P : PairLaw) (D : DiagonalLaw)
    {BP BD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    {n : ℕ} (S : Profile (Fin n)) (z : ℂ) :
    Integrable (fun w => ‖characteristicDeterminant (reciprocalMatrix P D S w) z‖^4)
      (sampleMeasure P D n) := by
  let L := (euclideanReciprocalMatrixLinear P D S).toContinuousLinearMap
  obtain ⟨B,hB⟩ := matrixCoordinateLaw_ae_norm_bounded P D hP hD n
  have hi : Integrable (fun x => ‖characteristicDeterminant (L x) z‖^4) (matrixCoordinateLaw P D n) :=
    continuous_integrable_of_ae_norm_le _ hB
      ((continuous_const.sub L.continuous).matrix_det.norm.pow 4)
  have hm : Measurable (fun w => ‖characteristicDeterminant (reciprocalMatrix P D S w) z‖^4) :=
    (reciprocalDeterminant_continuous P D S z).measurable.norm.pow_const 4
  exact ((euclideanMatrixSample_measurePreserving P D n).integrable_comp hm.aestronglyMeasurable).mp hi

theorem reciprocal_fourthMoment_regularized_log_bound_of_pos (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (hn : 0 < n) (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {ε η : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (hη : 0 < η) (z : ℂ)
    (hpos : 0 < fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z) :
    Real.log (fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z)/n ≤
      4*(∫ w, regularizedLogDet (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η
        ∂sampleMeasure P D n)+2*max CP CD*supportForwardConstant P D*ε/η^2 := by
  let μ := matrixCoordinateLaw P D n
  let L := (euclideanReciprocalMatrixLinear P D S).toContinuousLinearMap
  obtain ⟨B,hB⟩ := matrixCoordinateLaw_ae_norm_bounded P D hP hD n
  have hLS := matrixCoordinateLaw_logSobolev P D hP hD hLP hLD n
  have hMP := euclideanMatrixSample_measurePreserving P D n
  have hm : Measurable (fun w => ‖characteristicDeterminant (reciprocalMatrix P D S w) z‖^4) :=
    (reciprocalDeterminant_continuous P D S z).measurable.norm.pow_const 4
  have hmoment : (∫ x, ‖characteristicDeterminant (L x) z‖^4 ∂μ) =
      fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z :=
    integral_comp_measurePreserving hMP hm.aestronglyMeasurable
  have hinput : ∀ᵐ x ∂μ, ∀ v : Coordinates (matrixEuclideanDimension P D n),
      matrixFrobeniusSq (fderiv ℝ (fun y => L y) x v) ≤
        (2*supportForwardConstant P D)*ε*‖v‖^2 := by
    apply ae_of_all
    intro x v
    rw [L.fderiv]
    exact euclideanReciprocalMatrix_energy P D S hS hε hb v
  have hpositive : 0 < ∫ x, ‖characteristicDeterminant (L x) z‖^4 ∂μ := by rwa [hmoment]
  have hh := matrix_regularized_fourthMoment_bound_of_input hn μ hB hLS
    (mul_nonneg (by norm_num) (supportForwardConstant_pos P D).le) hε hη L.contDiff z hinput hpositive
  have hRm : Measurable (fun w => regularizedLogDet
      (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η) :=
    (contDiff_regularizedLogDet (ι := Fin n) 1 hη).continuous.measurable.comp
      (continuous_const.sub (reciprocalMatrix_continuous P D S)).measurable
  have hRmean : (∫ x, regularizedLogDet (Matrix.scalar (Fin n) z-L x) η ∂μ) =
      ∫ w, regularizedLogDet (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η
        ∂sampleMeasure P D n := integral_comp_measurePreserving hMP hRm.aestronglyMeasurable
  rw [hmoment,hRmean] at hh
  convert! hh using 1 <;> ring

theorem reciprocal_fourthMoment_regularized_exp_bound (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (hn : 0 < n) (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {ε η : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (hη : 0 < η) (z : ℂ) :
    fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z ≤
      Real.exp ((n:ℝ)*(4*(∫ w, regularizedLogDet (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η
        ∂sampleMeasure P D n)+2*max CP CD*supportForwardConstant P D*ε/η^2)) := by
  by_cases hpos : 0 < fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z
  · have hh := reciprocal_fourthMoment_regularized_log_bound_of_pos P D hP hD hLP hLD hn S hS hε hb hη z hpos
    have hN : (0:ℝ) < n := by exact_mod_cast hn
    have hlog := (div_le_iff₀ hN).mp hh
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hpos] at he
    simpa only [mul_comm] using! he
  · exact (le_of_not_gt hpos).trans (Real.exp_pos _).le

end EllipticLaw
