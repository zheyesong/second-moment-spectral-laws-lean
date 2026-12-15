module

public import EllipticLaw.Appendix.UniformCube

/-! # Appendix A.5: bounded support controls linear and mixed second moments -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory Filter

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem bounded_coordinates_linear_square (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    {B : ℝ} (hB : 0 ≤ B) (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (L : Coordinates d →L[ℝ] ℂ) :
    (∫ x, ‖L x‖ ^ 2 ∂μ) ≤ (‖L‖ * B) ^ 2 := by
  apply integral_square_le_of_ae_norm_bound μ (by positivity)
  exact hs.mono (fun x hx => L.le_opNorm_of_le hx)

theorem bounded_coordinates_product_square (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    {B : ℝ} (hB : 0 ≤ B) (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (L K : Coordinates d →L[ℝ] ℂ) :
    (∫ x, ‖L x * K x‖ ^ 2 ∂μ) ≤ (‖L‖ * ‖K‖ * B ^ 2) ^ 2 := by
  apply integral_square_le_of_ae_norm_bound μ (by positivity)
  filter_upwards [hs] with x hx
  rw [norm_mul]
  have h := mul_le_mul (L.le_opNorm_of_le hx) (K.le_opNorm_of_le hx) (norm_nonneg _) (by positivity)
  nlinarith

theorem vanishing_weight_of_bounded_nonnegative (p : ℕ → ℝ≥0) (a : ℕ → ℝ)
    (hp : Tendsto (fun m => (p m : ℝ)) atTop (nhds 0)) (ha : ∀ m, 0 ≤ a m)
    {C : ℝ} (hb : ∀ᶠ m in atTop, a m ≤ C) :
    Tendsto (fun m => (p m : ℝ) * a m) atTop (nhds 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall (fun m => mul_nonneg (p m).coe_nonneg (ha m)))
    (hb.mono (fun m hm => mul_le_mul_of_nonneg_left hm (p m).coe_nonneg))
  simpa only [zero_mul] using hp.mul_const C

theorem weighted_bounded_linear_moment_tendsto_zero (μ : ℕ → Measure (Coordinates d))
    [∀ m, IsProbabilityMeasure (μ m)] (p : ℕ → ℝ≥0)
    (hp : Tendsto (fun m => (p m : ℝ)) atTop (nhds 0)) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ᶠ m in atTop, ∀ᵐ x ∂μ m, ‖x‖ ≤ B) (L : Coordinates d →L[ℝ] ℂ) :
    Tendsto (fun m => (p m : ℝ) * ∫ x, ‖L x‖ ^ 2 ∂μ m) atTop (nhds 0) :=
  vanishing_weight_of_bounded_nonnegative p _ hp (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (hs.mono (fun m hm => bounded_coordinates_linear_square (μ m) hB hm L))

theorem weighted_bounded_product_moment_tendsto_zero (μ : ℕ → Measure (Coordinates d))
    [∀ m, IsProbabilityMeasure (μ m)] (p : ℕ → ℝ≥0)
    (hp : Tendsto (fun m => (p m : ℝ)) atTop (nhds 0)) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ᶠ m in atTop, ∀ᵐ x ∂μ m, ‖x‖ ≤ B) (L K : Coordinates d →L[ℝ] ℂ) :
    Tendsto (fun m => (p m : ℝ) * ∫ x, ‖L x * K x‖ ^ 2 ∂μ m) atTop (nhds 0) :=
  vanishing_weight_of_bounded_nonnegative p _ hp (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (hs.mono (fun m hm => bounded_coordinates_product_square (μ m) hB hm L K))

end EllipticLaw
