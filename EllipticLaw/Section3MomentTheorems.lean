module

public import EllipticLaw.Section3Theorem

/-! # Unconditional bounded-law statements of Lemma 3.3 and Proposition 3.2 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem regularizedPotentialUpper_bounded_proved (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) :
    RegularizedPotentialUpper P D S z (horizontalEllipticPotential P.rho z) :=
  regularizedPotentialUpper_of_heightTrace P D S z
    (hermitizedHeightTraceLimit_bounded P D hτ hP hD hLP hLD S z)

theorem bounded_law_fourthMoment_upper_proved (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) (hz : z≠0) :
    (∀ n, Integrable (fun w => ‖characteristicDeterminant
      (reciprocalMatrix P D (S.S n) w) z‖^4) (sampleMeasure P D (n+1))) ∧
    AsymptoticUpper (fun n => Real.log (fourthMoment (sampleMeasure P D (n+1))
      (reciprocalMatrix P D (S.S n)) z)/(n+1)) (4*horizontalEllipticPotential P.rho z) :=
  bounded_law_fourthMoment_upper_of_regularized_potential P D hP hD hLP hLD S z hz
    (horizontalEllipticPotential P.rho z)
    (regularizedPotentialUpper_bounded_proved P D hτ hP hD hLP hLD S z)

theorem bounded_law_pressure_and_ratio_proved (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) (hz : z ∉ focalSegment P.rho) :
    Tendsto (fun n => pressure (n+1) (secondMoment (sampleMeasure P D (n+1))
      (reciprocalMatrix P D (S.S n)) z)) atTop (nhds (horizontalEllipticPotential P.rho z)) ∧
    Tendsto (fun n => momentRatio (n+1) (secondMoment (sampleMeasure P D (n+1))
      (reciprocalMatrix P D (S.S n)) z) (fourthMoment (sampleMeasure P D (n+1))
        (reciprocalMatrix P D (S.S n)) z)) atTop (nhds 0) := by
  have hFourth := bounded_law_fourthMoment_upper_proved P D hτ hP hD hLP hLD S z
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
