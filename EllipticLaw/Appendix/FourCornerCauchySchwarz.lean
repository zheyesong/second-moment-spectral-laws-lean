module

public import EllipticLaw.Moments

/-! # Appendix A.3: two Cauchy--Schwarz steps for four independent corners -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem measurable_unit_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hbound : ∀ x, ‖f x‖ ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all μ hbound)

theorem integral_unit_norm_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hbound : ∀ x, ‖f x‖ ≤ 1) : ‖∫ x, f x ∂μ‖ ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (ae_of_all μ hbound)

theorem four_corner_integral_bound {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Y × Z → ℝ} (hf : Measurable f) (hbound : ∀ p, ‖f p‖ ≤ 1) :
    (∫ p, f p ∂μ.prod ν) ^ 4 ≤
      ∫ yy : Y × Y, ∫ zz : Z × Z,
        (f (yy.1, zz.1) * f (yy.2, zz.1)) *
          (f (yy.1, zz.2) * f (yy.2, zz.2)) ∂ν.prod ν ∂μ.prod μ := by
  let G : Z → ℝ := fun z => ∫ y, f (y, z) ∂μ
  let F : Y × Y → ℝ := fun yy => ∫ z, f (yy.1, z) * f (yy.2, z) ∂ν
  have hG : Measurable G := hf.stronglyMeasurable.integral_prod_left'.measurable
  have hGb : ∀ z, ‖G z‖ ≤ 1 := fun z => integral_unit_norm_bound μ (fun y => hbound (y, z))
  have hGi := measurable_unit_integrable ν hG hGb
  have hG2i := measurable_unit_integrable ν (hG.pow_const 2)
    (fun z => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hGb z))
  have hprod : Measurable (fun p : (Y × Y) × Z => f (p.1.1, p.2) * f (p.1.2, p.2)) := by
    apply Measurable.mul <;> exact hf.comp (by fun_prop)
  have hprodb : ∀ p : (Y × Y) × Z, ‖f (p.1.1, p.2) * f (p.1.2, p.2)‖ ≤ 1 := by
    intro p
    rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (hbound _) (hbound _) (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have hprodi := measurable_unit_integrable ((μ.prod μ).prod ν) hprod hprodb
  have hF : Measurable F := hprod.stronglyMeasurable.integral_prod_right'.measurable
  have hFb : ∀ yy, ‖F yy‖ ≤ 1 := fun yy =>
    integral_unit_norm_bound ν (fun z => hprodb (yy, z))
  have hFi := measurable_unit_integrable (μ.prod μ) hF hFb
  have hF2i := measurable_unit_integrable (μ.prod μ) (hF.pow_const 2)
    (fun yy => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hFb yy))
  have hp : (∫ p, f p ∂μ.prod ν) = ∫ z, G z ∂ν :=
    integral_prod_symm f (measurable_unit_integrable (μ.prod ν) hf hbound)
  have hQ : (∫ z, G z ^ 2 ∂ν) = ∫ yy, F yy ∂μ.prod μ := by
    calc
      _ = ∫ z, ∫ yy : Y × Y, f (yy.1, z) * f (yy.2, z) ∂μ.prod μ ∂ν := by
        apply integral_congr_ae (ae_of_all ν _)
        intro z
        simpa only [G, pow_two] using (integral_prod_mul (μ := μ) (ν := μ)
          (fun y => f (y, z)) (fun y => f (y, z))).symm
      _ = _ := (integral_integral_swap hprodi).symm
  have h1 := integral_sq_le_integral_square hGi hG2i
  have h2 := integral_sq_le_integral_square hFi hF2i
  rw [← hp, hQ] at h1
  calc
    _ = ((∫ p, f p ∂μ.prod ν) ^ 2) ^ 2 := by ring
    _ ≤ (∫ yy, F yy ∂μ.prod μ) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ ∫ yy, F yy ^ 2 ∂μ.prod μ := h2
    _ = _ := by
      apply integral_congr_ae (ae_of_all (μ.prod μ) _)
      intro yy
      simpa only [F, pow_two] using (integral_prod_mul (μ := ν) (ν := ν)
        (fun z => f (yy.1, z) * f (yy.2, z)) (fun z => f (yy.1, z) * f (yy.2, z))).symm

end EllipticLaw
