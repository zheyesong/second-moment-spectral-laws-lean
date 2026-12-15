module

public import EllipticLaw.Appendix.GaussianFourthMomentBound
public import EllipticLaw.Section3GeneralRegularization
public import EllipticLaw.Section3AllShifts

/-! # The unbounded Gaussian clauses of Lemma 3.3 and Proposition 3.2 -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem gaussian_law_fourthMoment_exponential_upper_proved (P : PairLaw) (D : DiagonalLaw)
    [IsGaussian P.law] [IsGaussian D.law] (hτ : P.tau=(P.rho:ℂ))
    (S : ProfileSequence) (z : ℂ) :
    (∀ n, Integrable (fun w => ‖characteristicDeterminant
      (reciprocalMatrix P D (S.S n) w) z‖^4) (sampleMeasure P D (n+1))) ∧
    AsymptoticExponentialUpper (fun n => fourthMoment (sampleMeasure P D (n+1))
      (reciprocalMatrix P D (S.S n)) z) (4*horizontalEllipticPotential P.rho z) := by
  refine ⟨fun n => (reciprocal_gaussian_fourthMoment_regularized_exp_bound P D (Nat.succ_pos n)
    (S.S n) (S.stochastic n).nonneg (S.epsilon_nonneg n) (S.entry_le n)
      (by norm_num : (0:ℝ) < 1) z).1,?_⟩
  intro δ hδ
  let η := δ/16
  have hη : 0 < η := by positivity
  have hReg := regularizedPotentialUpper_proved P D hτ S z
  have herr : Tendsto (fun n =>
      96*matrixGaussianCovarianceBound P D*supportForwardConstant P D*S.epsilon n/η^2)
      atTop (nhds 0) := by
    simpa only [mul_zero,zero_div] using!
      (S.vanishing.const_mul (96*matrixGaussianCovarianceBound P D*supportForwardConstant P D)).div_const (η^2)
  filter_upwards [hReg η hη (δ/16) (by positivity),
    (tendsto_order.mp herr).2 (δ/2) (by positivity)] with n hn he
  have hfinite := (reciprocal_gaussian_fourthMoment_regularized_exp_bound P D (Nat.succ_pos n)
    (S.S n) (S.stochastic n).nonneg (S.epsilon_nonneg n) (S.entry_le n) hη z).2
  apply hfinite.trans
  apply Real.exp_le_exp.mpr
  simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ (n+1:ℝ) by positivity)
  dsimp only [η] at hn he ⊢
  linarith

theorem gaussian_law_fourthMoment_upper_proved (P : PairLaw) (D : DiagonalLaw)
    [IsGaussian P.law] [IsGaussian D.law] (hτ : P.tau=(P.rho:ℂ))
    (S : ProfileSequence) (z : ℂ) (hz : z≠0) :
    (∀ n, Integrable (fun w => ‖characteristicDeterminant
      (reciprocalMatrix P D (S.S n) w) z‖^4) (sampleMeasure P D (n+1))) ∧
    AsymptoticUpper (fun n => Real.log (fourthMoment (sampleMeasure P D (n+1))
      (reciprocalMatrix P D (S.S n)) z)/(n+1)) (4*horizontalEllipticPotential P.rho z) := by
  have hF := gaussian_law_fourthMoment_exponential_upper_proved P D hτ S z
  refine ⟨hF.1,asymptoticUpper_log_of_exponential_upper hF.2 ?_⟩
  apply Eventually.of_forall
  intro n
  exact determinant_fourthMoment_pos_of_ae_ne_zero (sampleMeasure P D (n+1))
    (determinant_log_integrability_off_zero P D (S.S n) (S.stochastic n).symmetric hz).1 (hF.1 n)

theorem gaussian_law_pressure_and_ratio_proved (P : PairLaw) (D : DiagonalLaw)
    [IsGaussian P.law] [IsGaussian D.law] (hτ : P.tau=(P.rho:ℂ))
    (S : ProfileSequence) (z : ℂ) (hz : z ∉ focalSegment P.rho) :
    Tendsto (fun n => pressure (n+1) (secondMoment (sampleMeasure P D (n+1))
      (reciprocalMatrix P D (S.S n)) z)) atTop (nhds (horizontalEllipticPotential P.rho z)) ∧
    Tendsto (fun n => momentRatio (n+1) (secondMoment (sampleMeasure P D (n+1))
      (reciprocalMatrix P D (S.S n)) z) (fourthMoment (sampleMeasure P D (n+1))
        (reciprocalMatrix P D (S.S n)) z)) atTop (nhds 0) := by
  have hFourth := gaussian_law_fourthMoment_upper_proved P D hτ S z
    (ne_zero_of_not_mem_focalSegment P.rho hz)
  have hM (n : ℕ) : 0 < secondMoment (sampleMeasure P D (n+1)) (reciprocalMatrix P D (S.S n)) z := by
    apply secondMoment_pos_of_matching_ne_zero P D (S.S n) (S.stochastic n).nonneg
      (S.stochastic n).symmetric
    rw [hτ]
    exact matchingValue_ne_zero_off_focalSegment (S.S n) (S.stochastic n).nonneg
      (S.stochastic n).symmetric (fun i => (S.stochastic n).row_sum i |>.le)
      P.rho (norm_nonneg _) hz Finset.univ
  have hMF (n : ℕ) := secondMoment_sq_le_fourthMoment (reciprocalMatrix P D (S.S n)) z
    (determinant_square_integrable P D (S.S n) (S.stochastic n).symmetric z) (hFourth.1 n)
  exact pressure_and_ratio_of_analytic_inputs hM hMF (gaussianReduction P D S hτ z hz)
    (gaussianPressureLower_proved S (norm_nonneg P.tau) P.tau_lt_one z hz) hFourth.2

end EllipticLaw
