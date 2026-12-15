module

public import EllipticLaw.Appendix.NonnegativeFiberBounds
public import EllipticLaw.Moments
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Jensen's square bound integrated over an outer measure -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integrable_mean_square_le_product_square {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [SigmaFinite ν] (F : Ω × Ξ → ℝ) (hF : Measurable F)
    (h2 : Integrable (fun p => F p ^ 2) (μ.prod ν)) :
    Integrable (fun y => (∫ x, F (x, y) ∂μ) ^ 2) ν ∧
      (∫ y, (∫ x, F (x, y) ∂μ) ^ 2 ∂ν) ≤ ∫ p, F p ^ 2 ∂μ.prod ν := by
  have hm : Measurable (fun y => (∫ x, F (x, y) ∂μ) ^ 2) :=
    hF.stronglyMeasurable.integral_prod_left'.measurable.pow_const 2
  have hb : ∀ᵐ y ∂ν, (∫ x, F (x, y) ∂μ) ^ 2 ≤ ∫ x, F (x, y) ^ 2 ∂μ := by
    filter_upwards [h2.prod_left_ae] with y hy
    have hFy : AEStronglyMeasurable (fun x => F (x, y)) μ := (hF.comp measurable_prodMk_right).aestronglyMeasurable
    have hi : Integrable (fun x => F (x, y)) μ :=
      ((memLp_two_iff_integrable_sq hFy).mpr hy).integrable (by norm_num)
    exact integral_sq_le_integral_square hi hy
  have hi : Integrable (fun y => (∫ x, F (x, y) ∂μ) ^ 2) ν :=
    h2.integral_prod_right.mono_nonneg hm.aestronglyMeasurable
      (ae_of_all _ (fun y => sq_nonneg _)) hb
  refine ⟨hi, ?_⟩
  exact (integral_mono_ae hi h2.integral_prod_right hb).trans_eq (integral_prod_symm _ h2).symm

end EllipticLaw
