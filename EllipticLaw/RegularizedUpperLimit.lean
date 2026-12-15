module

public import EllipticLaw.Appendix.ReciprocalFourthMomentBound
public import EllipticLaw.GaussianReduction

/-! # Removing regularization in Lemma 3.3 for the actual bounded law

This module isolates the regularized expected-potential upper bound as an
intermediate hypothesis. Its witness is proved in Section3GeneralRegularization
using the bounded-block resolvent limit. The finite LSI and gradient calculation
is proved below; the final Section3Theorem has no such analytic hypothesis.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def RegularizedPotentialUpper (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (z : ℂ) (U : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → AsymptoticUpper
    (fun n => ∫ w, regularizedLogDet
      (Matrix.scalar (Fin (n + 1)) z - reciprocalMatrix P D (S.S n) w) η
        ∂sampleMeasure P D (n + 1)) (U + η)

theorem bounded_law_fourthMoment_upper_of_regularized_potential
    (P : PairLaw) (D : DiagonalLaw) {BP BD CP CD : ℝ}
    (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) (hz : z ≠ 0) (U : ℝ)
    (hReg : RegularizedPotentialUpper P D S z U) :
    (∀ n, Integrable (fun w => ‖characteristicDeterminant
      (reciprocalMatrix P D (S.S n) w) z‖ ^ 4) (sampleMeasure P D (n + 1))) ∧
    AsymptoticUpper (fun n => Real.log (fourthMoment (sampleMeasure P D (n + 1))
      (reciprocalMatrix P D (S.S n)) z) / (n + 1)) (4 * U) := by
  have hfinite (n : ℕ) (η : ℝ) (hη : 0 < η) :=
    reciprocal_fourthMoment_regularized_bound P D hP hD hLP hLD (Nat.succ_pos n)
      (S.S n) (S.stochastic n).nonneg (S.stochastic n).symmetric
      (S.epsilon_nonneg n) (S.entry_le n) hη z hz
  refine ⟨fun n => (hfinite n 1 zero_lt_one).1, ?_⟩
  apply remove_regularization_upper
  intro η hη δ hδ
  have herr : Tendsto
      (fun n => 2 * max CP CD * supportForwardConstant P D * S.epsilon n / η ^ 2)
      atTop (nhds 0) := by
    simpa only [mul_zero, zero_div] using!
      (S.vanishing.const_mul (2 * max CP CD * supportForwardConstant P D)).div_const (η ^ 2)
  filter_upwards [hReg η hη (δ / 8) (by positivity),
    (tendsto_order.mp herr).2 (δ / 2) (by positivity)] with n hn he
  have hh := (hfinite n η hη).2.2
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at hh
  linarith

end EllipticLaw
