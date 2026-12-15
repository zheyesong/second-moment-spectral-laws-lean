module

public import EllipticLaw.Appendix.MatchingRootMomentConvergence
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Beta-law moments for an explicit semicircle comparison measure

The beta law is mathlib's concrete absolutely continuous probability measure.
Multiplication of its density by a power shifts the first parameter, giving
integrability, raw moments and their recurrence.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem betaPDFReal_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ betaPDFReal α β x := by
  unfold betaPDFReal
  split_ifs with hx
  · simpa only [betaPDFReal, ite_eq_left hx] using! (betaPDFReal_pos hx.1 hx.2 hα hβ).le
  · exact le_rfl

theorem betaPDF_measurable (α β : ℝ) : Measurable (betaPDF α β) :=
  ENNReal.measurable_ofReal.comp (measurable_betaPDFReal α β)

theorem ae_betaMeasure_mem_Ioo (α β : ℝ) : ∀ᵐ x ∂betaMeasure α β, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [betaMeasure, ae_withDensity_iff (betaPDF_measurable α β)]
  apply ae_of_all
  intro x hx
  by_contra hnot
  apply hx
  change ¬ (0 < x ∧ x < 1) at hnot
  simp only [betaPDF, betaPDFReal, ite_eq_right hnot, ENNReal.ofReal_zero]

theorem betaPDFReal_integrable {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (betaPDFReal α β) volume := by
  have := isProbabilityMeasureBeta hα hβ
  have hiB : Integrable (fun _ : ℝ => (1 : ℝ)) (betaMeasure α β) := integrable_const _
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.withDensity (betaPDF α β)) := by
    simpa only [betaMeasure] using! hiB
  have hh := (integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure ℝ)) (betaPDF_measurable α β)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))).mp hi
  simpa only [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_nonneg hα hβ _), smul_eq_mul, mul_one] using! hh

theorem integral_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∫ x, betaPDFReal α β x) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (betaPDFReal_nonneg hα hβ))
    (measurable_betaPDFReal α β).aestronglyMeasurable]
  change ENNReal.toReal (∫⁻ x, betaPDF α β x) = 1
  rw [lintegral_betaPDF_eq_one hα hβ, ENNReal.toReal_one]

theorem betaPDFReal_power_tilt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) (x : ℝ) :
    betaPDFReal α β x * x ^ n =
      (beta (α + n) β / beta α β) * betaPDFReal (α + n) β x := by
  have hαn : 0 < α + (n : ℝ) := add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg _)
  have hB : beta α β ≠ 0 := (beta_pos hα hβ).ne'
  have hBn : beta (α + n) β ≠ 0 := (beta_pos hαn hβ).ne'
  by_cases hx : 0 < x ∧ x < 1
  · rw [betaPDFReal, betaPDFReal, ite_eq_left hx, ite_eq_left hx]
    have hp : x ^ n * x ^ (α - 1) = x ^ (α + n - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx.1]
      congr 1
      ring
    calc
      _ = (1 / beta α β) * (x ^ n * x ^ (α - 1)) * (1 - x) ^ (β - 1) := by ring
      _ = _ := by rw [hp]; field_simp
  · simp only [betaPDFReal, ite_eq_right hx, zero_mul, mul_zero]

theorem betaMeasure_power_integrable {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (betaMeasure α β) := by
  rw [betaMeasure]
  apply (integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure ℝ)) (betaPDF_measurable α β)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))).mpr
  have hi := (betaPDFReal_integrable (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg n)) hβ).const_mul
    (beta (α + n) β / beta α β)
  apply hi.congr
  apply ae_of_all
  intro x
  change (beta (α + n) β / beta α β) * betaPDFReal (α + n) β x =
    (betaPDF α β x).toReal * x ^ n
  rw [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_nonneg hα hβ x),
    betaPDFReal_power_tilt hα hβ n x]

theorem integral_betaMeasure_power {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂betaMeasure α β) = beta (α + n) β / beta α β := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul (betaPDF_measurable α β)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  have he : (fun x : ℝ => (betaPDF α β x).toReal • x ^ n) =
      (fun x => (beta (α + n) β / beta α β) * betaPDFReal (α + n) β x) := by
    funext x
    rw [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_nonneg hα hβ x), smul_eq_mul,
      betaPDFReal_power_tilt hα hβ n x]
  rw [he, integral_const_mul,
    integral_betaPDFReal (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg n)) hβ, mul_one]

theorem beta_add_one_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    beta (α + 1) β = α / (α + β) * beta α β := by
  have hs : α + β ≠ 0 := (add_pos hα hβ).ne'
  have hG : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  unfold beta
  rw [Real.Gamma_add_one hα.ne', show (α + 1) + β = (α + β) + 1 by ring,
    Real.Gamma_add_one hs]
  field_simp

theorem integral_betaMeasure_power_succ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 1) ∂betaMeasure α β) =
      (α + n) / (α + β + n) * ∫ x : ℝ, x ^ n ∂betaMeasure α β := by
  rw [integral_betaMeasure_power hα hβ, integral_betaMeasure_power hα hβ]
  have hn : α + ((n + 1 : ℕ) : ℝ) = (α + n) + 1 := by push_cast; ring
  rw [hn, beta_add_one_left (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg n)) hβ]
  rw [show (α + (n : ℝ)) + β = α + β + n by ring]
  ring

end EllipticLaw
