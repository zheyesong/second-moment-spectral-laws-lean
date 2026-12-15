module

public import EllipticLaw.Appendix.ResamplingCentering

/-! # Jensen preserves logarithmic resampling bounds when future coordinates are averaged -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem averaged_resampling_exponentialMoment {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Ω × Ξ → ℝ} (hF : Measurable F) (hiF : Integrable F (μ.prod ν))
    {q : ℝ} (hq : 0 ≤ q)
    (hi : Integrable (fun p : (Ω × Ω) × Ξ =>
      Real.exp (q * |F (p.1.1, p.2) - F (p.1.2, p.2)|)) ((μ.prod μ).prod ν)) :
    Integrable (fun p : Ω × Ω => Real.exp (q *
      |(∫ y, F (p.1, y) ∂ν) - ∫ y, F (p.2, y) ∂ν|)) (μ.prod μ) ∧
      (∫ p : Ω × Ω, Real.exp (q *
        |(∫ y, F (p.1, y) ∂ν) - ∫ y, F (p.2, y) ∂ν|) ∂μ.prod μ) ≤
        ∫ p : (Ω × Ω) × Ξ, Real.exp (q * |F (p.1.1, p.2) - F (p.1.2, p.2)|)
          ∂(μ.prod μ).prod ν := by
  have hfirst : ∀ᵐ p : Ω × Ω ∂μ.prod μ, Integrable (fun y => F (p.1, y)) ν :=
    (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hiF.prod_right_ae
  have hsecond : ∀ᵐ p : Ω × Ω ∂μ.prod μ, Integrable (fun y => F (p.2, y)) ν :=
    (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hiF.prod_right_ae
  have hpoint : ∀ᵐ p : Ω × Ω ∂μ.prod μ,
      Real.exp (q * |(∫ y, F (p.1, y) ∂ν) - ∫ y, F (p.2, y) ∂ν|) ≤
        ∫ y, Real.exp (q * |F (p.1, y) - F (p.2, y)|) ∂ν := by
    filter_upwards [hfirst, hsecond, hi.prod_right_ae] with p hp1 hp2 hpi
    have hdiff : Integrable (fun y => F (p.1, y) - F (p.2, y)) ν := hp1.sub hp2
    have hh := exp_abs_integral_le_integral_exp_abs ν hdiff hq hpi
    rwa [integral_sub hp1 hp2] at hh
  have hmean : Measurable (fun x => ∫ y, F (x, y) ∂ν) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable (fun p : Ω × Ω => Real.exp (q *
      |(∫ y, F (p.1, y) ∂ν) - ∫ y, F (p.2, y) ∂ν|)) :=
    (measurable_const.mul (((hmean.comp measurable_fst).sub (hmean.comp measurable_snd)).abs)).exp
  have hint := hi.integral_prod_left.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all (μ.prod μ) (fun _ => Real.exp_nonneg _)) hpoint
  refine ⟨hint, ?_⟩
  have hh := integral_mono_ae hint hi.integral_prod_left hpoint
  rwa [← integral_prod _ hi] at hh

end EllipticLaw
