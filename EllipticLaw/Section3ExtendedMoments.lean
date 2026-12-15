module

public import EllipticLaw.Section3GaussianMoments
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # The literal extended-logarithm fourth-moment limsup in Lemma 3.3

The normalized logarithm is `-infinity` when the moment vanishes. This
packages the all-shift exponential estimates in the paper's limsup notation.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

/-- The normalized extended logarithm, with `log 0 = -infinity`. -/
def extendedNormalizedLog (n : ℕ) (x : ℝ) : EReal :=
  (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal x)

@[simp] theorem extendedNormalizedLog_zero (n : ℕ) :
    extendedNormalizedLog n 0 = ⊥ := by
  simp only [extendedNormalizedLog, ENNReal.ofReal_zero, ENNReal.log_zero]
  exact EReal.coe_mul_bot_of_pos (by positivity)

theorem extendedNormalizedLog_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    extendedNormalizedLog n x = ((Real.log x / (n + 1 : ℝ) : ℝ) : EReal) := by
  rw [extendedNormalizedLog, ENNReal.log_ofReal_of_pos hx, ← EReal.coe_mul]
  congr 1
  ring

theorem extendedNormalizedLog_le_of_exponential_bound {n : ℕ} {x a : ℝ}
    (hx : x ≤ Real.exp ((n + 1 : ℝ) * a)) :
    extendedNormalizedLog n x ≤ (a : EReal) := by
  by_cases hp : 0 < x
  · rw [extendedNormalizedLog_of_pos n hp]
    apply EReal.coe_le_coe_iff.mpr
    apply (div_le_iff₀ (show 0 < (n + 1 : ℝ) by positivity)).mpr
    have hh := Real.log_le_log hp hx
    rw [Real.log_exp] at hh
    simpa only [mul_comm] using hh
  · have hz : ENNReal.ofReal x = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp)
    rw [extendedNormalizedLog, hz, ENNReal.log_zero, EReal.coe_mul_bot_of_pos (by positivity)]
    exact bot_le

theorem extendedNormalizedLog_le_iff {n : ℕ} {x a : ℝ} :
    extendedNormalizedLog n x ≤ (a : EReal) ↔ x ≤ Real.exp ((n + 1 : ℝ) * a) := by
  refine ⟨?_, extendedNormalizedLog_le_of_exponential_bound⟩
  intro h
  by_cases hp : 0 < x
  · rw [extendedNormalizedLog_of_pos n hp] at h
    have hh := EReal.coe_le_coe_iff.mp h
    have hb := (div_le_iff₀ (show 0 < (n + 1 : ℝ) by positivity)).mp hh
    exact (Real.log_le_iff_le_exp hp).mp (by simpa only [mul_comm] using hb)
  · exact (le_of_not_gt hp).trans (Real.exp_pos _).le

theorem extended_log_limsup_le_of_exponential_upper {f : ℕ → ℝ} {a : ℝ}
    (h : AsymptoticExponentialUpper f a) :
    limsup (fun n => extendedNormalizedLog n (f n)) atTop ≤ (a : EReal) := by
  apply (Filter.limsup_le_iff (f := atTop)).mpr
  intro y hy
  obtain ⟨b, hab, hby⟩ := EReal.exists_between_coe_real hy
  have habReal : a < b := EReal.coe_lt_coe_iff.mp hab
  filter_upwards [h (b - a) (sub_pos.mpr habReal)] with n hn
  have hh := extendedNormalizedLog_le_of_exponential_bound hn
  have he : a + (b - a) = b := by ring
  rw [he] at hh
  exact hh.trans_lt hby

theorem exponential_upper_iff_extended_log_limsup_le {f : ℕ → ℝ} {a : ℝ} :
    AsymptoticExponentialUpper f a ↔
      limsup (fun n => extendedNormalizedLog n (f n)) atTop ≤ (a : EReal) := by
  refine ⟨extended_log_limsup_le_of_exponential_upper, ?_⟩
  intro h δ hδ
  have hb : (a : EReal) < ((a + δ : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  have he := eventually_lt_of_limsup_lt (h.trans_lt hb)
  filter_upwards [he] with n hn
  exact extendedNormalizedLog_le_iff.mp hn.le

theorem bounded_law_fourthMoment_extended_limsup_proved (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau = (P.rho : ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) :
    limsup (fun n => extendedNormalizedLog n (fourthMoment (sampleMeasure P D (n + 1))
      (reciprocalMatrix P D (S.S n)) z)) atTop ≤
        ((4 * horizontalEllipticPotential P.rho z : ℝ) : EReal) := by
  exact extended_log_limsup_le_of_exponential_upper
    (bounded_law_fourthMoment_exponential_upper_proved P D hτ hP hD hLP hLD S z).2

theorem gaussian_law_fourthMoment_extended_limsup_proved (P : PairLaw) (D : DiagonalLaw)
    [IsGaussian P.law] [IsGaussian D.law] (hτ : P.tau = (P.rho : ℂ))
    (S : ProfileSequence) (z : ℂ) :
    limsup (fun n => extendedNormalizedLog n (fourthMoment (sampleMeasure P D (n + 1))
      (reciprocalMatrix P D (S.S n)) z)) atTop ≤
        ((4 * horizontalEllipticPotential P.rho z : ℝ) : EReal) := by
  exact extended_log_limsup_le_of_exponential_upper
    (gaussian_law_fourthMoment_exponential_upper_proved P D hτ S z).2

end EllipticLaw
