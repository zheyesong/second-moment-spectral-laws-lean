module

public import EllipticLaw.Moments

/-! # The first absolute moment is bounded by the fourth-moment root -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integral_abs_le_fourth_root {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf4 : Integrable (fun x => f x ^ 4) μ) :
    (∫ x, |f x| ∂μ) ≤ Real.sqrt (Real.sqrt (∫ x, f x ^ 4 ∂μ)) := by
  have hf2 : Integrable (fun x => f x ^ 2) μ := by
    apply ((integrable_const (1 : ℝ)).add hf4).mono_nonneg (hf.aestronglyMeasurable.pow 2)
      (ae_of_all μ (fun _ => sq_nonneg _))
    exact ae_of_all μ (fun x => by
      change f x ^ 2 ≤ 1 + f x ^ 4
      nlinarith [sq_nonneg (f x ^ 2 - 1)])
  have h1 := integral_sq_le_integral_square hf.abs (show Integrable (fun x => |f x| ^ 2) μ by
    simpa only [sq_abs] using! hf2)
  simp only [sq_abs] at h1
  have h2 := integral_sq_le_integral_square hf2 (show Integrable (fun x => (f x ^ 2) ^ 2) μ by
    simpa only [← pow_mul] using! hf4)
  have hF : 0 ≤ ∫ x, f x ^ 4 ∂μ := integral_nonneg (fun _ => by positivity)
  have hS : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hh : (∫ x, f x ^ 2 ∂μ) ≤ Real.sqrt (∫ x, f x ^ 4 ∂μ) :=
    (Real.le_sqrt hS hF).mpr (by simpa only [← pow_mul] using! h2)
  exact (Real.le_sqrt (integral_nonneg (fun _ => abs_nonneg _)) (Real.sqrt_nonneg _)).mpr (h1.trans hh)

theorem integral_abs_le_dimension_fourth_root {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf4 : Integrable (fun x => f x ^ 4) μ)
    {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (hb : (∫ x, f x ^ 4 ∂μ) ≤ C * N ^ 2) :
    (∫ x, |f x| ∂μ) ≤ Real.sqrt (Real.sqrt C) * Real.sqrt N := by
  have hh := (integral_abs_le_fourth_root μ hf hf4).trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hb))
  rw [Real.sqrt_mul hC, Real.sqrt_sq hN, Real.sqrt_mul (Real.sqrt_nonneg C)] at hh
  exact hh

end EllipticLaw
