module

public import EllipticLaw.Basic

/-! # Jensen contraction from resampling to a centered exponential moment -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exp_abs_integral_le_integral_exp_abs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) {q : ℝ} (hq : 0 ≤ q)
    (he : Integrable (fun x => Real.exp (q * |f x|)) μ) :
    Real.exp (q * |∫ x, f x ∂μ|) ≤ ∫ x, Real.exp (q * |f x|) ∂μ := by
  have hn : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    simpa only [Real.norm_eq_abs] using! norm_integral_le_integral_norm f
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all μ (fun x => Set.mem_univ (q * |f x|))) (hf.abs.const_mul q) he
  rw [integral_const_mul] at hj
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hq)).trans hj

theorem resampling_centered_exponentialMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (hfi : Integrable f μ) {q : ℝ} (hq : 0 ≤ q)
    (hi : Integrable (fun p : Ω × Ω => Real.exp (q * |f p.1 - f p.2|)) (μ.prod μ)) :
    Integrable (fun x => Real.exp (q * |f x - ∫ y, f y ∂μ|)) μ ∧
      (∫ x, Real.exp (q * |f x - ∫ y, f y ∂μ|) ∂μ) ≤
        ∫ p : Ω × Ω, Real.exp (q * |f p.1 - f p.2|) ∂μ.prod μ := by
  have hpoint : ∀ᵐ x ∂μ, Real.exp (q * |f x - ∫ y, f y ∂μ|) ≤
      ∫ y, Real.exp (q * |f x - f y|) ∂μ := by
    filter_upwards [hi.prod_right_ae] with x hx
    have hdiff : Integrable (fun y => f x - f y) μ := (integrable_const _).sub hfi
    have hh := exp_abs_integral_le_integral_exp_abs μ hdiff hq hx
    rw [integral_sub (integrable_const _) hfi] at hh
    simpa only [integral_const, probReal_univ, one_smul] using! hh
  have hint : Integrable (fun x => Real.exp (q * |f x - ∫ y, f y ∂μ|)) μ :=
    hi.integral_prod_left.mono_nonneg
      ((measurable_const.mul ((hf.sub measurable_const).abs)).exp.aestronglyMeasurable)
      (ae_of_all μ (fun _ => Real.exp_nonneg _)) hpoint
  refine ⟨hint, ?_⟩
  have hh := integral_mono_ae hint hi.integral_prod_left hpoint
  rwa [← integral_prod _ hi] at hh

end EllipticLaw
