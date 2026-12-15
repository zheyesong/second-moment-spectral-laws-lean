module

public import EllipticLaw.Appendix.NonnegativeEntropyTensorization

/-! # Measurability and integrability of conditional entropy on independent spaces -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem conditionalEntropy_measurable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ν : Measure Ξ) [SFinite ν] {G : Ω × Ξ → ℝ} (hG : Measurable G) :
    Measurable (fun x => functionalEntropy ν (fun y => G (x, y))) := by
  have h1 : Measurable (fun x => ∫ y, G (x, y) * Real.log (G (x, y)) ∂ν) :=
    (hG.mul hG.log).stronglyMeasurable.integral_prod_right'.measurable
  have h2 : Measurable (fun x => ∫ y, G (x, y) ∂ν) :=
    hG.stronglyMeasurable.integral_prod_right'.measurable
  exact h1.sub (h2.mul h2.log)

theorem bounded_conditionalEntropy_bound {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {G : Ω × Ξ → ℝ} (hG : Measurable G)
    {B : ℝ} (hB : 0 ≤ B) (hlo : ∀ p, 0 ≤ G p) (hhi : ∀ p, G p ≤ B) (x : Ω) :
    |functionalEntropy ν (fun y => G (x, y))| ≤ 2 * (1 + B ^ 2) := by
  have hsec := (nonnegative_bounded_integrable ν (hG.comp (by fun_prop)) hB
    (fun y => hlo (x, y)) (fun y => hhi (x, y))).1
  have hm0 : 0 ≤ ∫ y, G (x, y) ∂ν := integral_nonneg (fun y => hlo (x, y))
  have hmB : (∫ y, G (x, y) ∂ν) ≤ B := by
    simpa using integral_mono hsec (integrable_const B) (fun y => hhi (x, y))
  have hpoint : ∀ y, ‖G (x, y) * Real.log (G (x, y))‖ ≤ 1 + B ^ 2 := by
    intro y
    rw [Real.norm_eq_abs]
    exact (nonnegative_mul_log_abs_bound (hlo (x, y))).trans (by nlinarith [hhi (x, y), hlo (x, y)])
  have hi : |∫ y, G (x, y) * Real.log (G (x, y)) ∂ν| ≤ 1 + B ^ 2 := by
    simpa only [Real.norm_eq_abs, probReal_univ, one_mul, mul_one] using
      norm_integral_le_of_norm_le_const (ae_of_all ν hpoint)
  have hm : |(∫ y, G (x, y) ∂ν) * Real.log (∫ y, G (x, y) ∂ν)| ≤ 1 + B ^ 2 :=
    (nonnegative_mul_log_abs_bound hm0).trans (by nlinarith)
  unfold functionalEntropy
  exact (abs_sub _ _).trans (by linarith)

theorem conditionalEntropy_integrable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {G : Ω × Ξ → ℝ} (hG : Measurable G) {B : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ p, 0 ≤ G p) (hhi : ∀ p, G p ≤ B) :
    Integrable (fun x => functionalEntropy ν (fun y => G (x, y))) μ :=
  bounded_measurable_real_integrable μ (conditionalEntropy_measurable ν hG)
    (bounded_conditionalEntropy_bound ν hG hB hlo hhi)

end EllipticLaw
