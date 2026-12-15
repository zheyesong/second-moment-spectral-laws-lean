module

public import EllipticLaw.Section3MomentTheorems
public import EllipticLaw.Appendix.ReciprocalFourthMomentAllShifts

/-! # Lemma 3.3 at every shift, including vanishing fourth moments

The exponential form is equivalent to the paper's logarithmic limsup bound
with extended logarithms. It handles a zero moment directly and does not use
Lean's real-valued convention `Real.log 0 = 0` for that case.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def AsymptoticExponentialUpper (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, f n ≤ Real.exp ((n+1:ℝ)*(a+δ))

theorem asymptoticUpper_log_of_exponential_upper {f : ℕ → ℝ} {a : ℝ}
    (h : AsymptoticExponentialUpper f a) (hpos : ∀ᶠ n in atTop, 0 < f n) :
    AsymptoticUpper (fun n => Real.log (f n)/(n+1:ℝ)) a := by
  intro δ hδ
  filter_upwards [h δ hδ,hpos] with n hn hp
  have hh := Real.log_le_log hp hn
  rw [Real.log_exp] at hh
  apply (div_le_iff₀ (show 0 < (n+1:ℝ) by positivity)).mpr
  simpa only [mul_comm] using! hh

theorem bounded_law_fourthMoment_exponential_upper_proved (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) :
    (∀ n, Integrable (fun w => ‖characteristicDeterminant
      (reciprocalMatrix P D (S.S n) w) z‖^4) (sampleMeasure P D (n+1))) ∧
    AsymptoticExponentialUpper (fun n => fourthMoment (sampleMeasure P D (n+1))
      (reciprocalMatrix P D (S.S n)) z) (4*horizontalEllipticPotential P.rho z) := by
  refine ⟨fun n => reciprocal_fourthMoment_integrable_bounded P D hP hD (S.S n) z,?_⟩
  intro δ hδ
  let η := δ/16
  have hη : 0 < η := by positivity
  have hReg := regularizedPotentialUpper_bounded_proved P D hτ hP hD hLP hLD S z
  have herr : Tendsto (fun n => 2*max CP CD*supportForwardConstant P D*S.epsilon n/η^2)
      atTop (nhds 0) := by
    simpa only [mul_zero,zero_div] using!
      (S.vanishing.const_mul (2*max CP CD*supportForwardConstant P D)).div_const (η^2)
  filter_upwards [hReg η hη (δ/16) (by positivity),
    (tendsto_order.mp herr).2 (δ/2) (by positivity)] with n hn he
  have hfinite := reciprocal_fourthMoment_regularized_exp_bound P D hP hD hLP hLD (Nat.succ_pos n)
    (S.S n) (S.stochastic n).nonneg (S.epsilon_nonneg n) (S.entry_le n) hη z
  apply hfinite.trans
  apply Real.exp_le_exp.mpr
  simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ (n+1:ℝ) by positivity)
  dsimp only [η] at hn he ⊢
  linarith

end EllipticLaw
