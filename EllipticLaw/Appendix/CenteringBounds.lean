module

public import EllipticLaw.Appendix.RedrawError

/-! # Appendix A.5: centering does not require separate fourth moments -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

theorem norm_centered_product_shift_sq (u v a b : ℂ) :
    ‖(u - a) * (v - b) - u * v‖ ^ 2 ≤
      4 * (‖a‖ ^ 2 * ‖v‖ ^ 2 + ‖b‖ ^ 2 * ‖u‖ ^ 2 + ‖a‖ ^ 2 * ‖b‖ ^ 2) := by
  have he : (u - a) * (v - b) - u * v = a * b - (a * v + b * u) := by ring
  rw [he]
  have h₁ := norm_sub_sq_bound (a * b) (a * v + b * u)
  have h₂ := norm_sub_sq_bound (a * v) (-(b * u))
  simp only [sub_neg_eq_add, norm_neg, norm_mul, mul_pow] at h₁ h₂
  nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖)]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem memLp_centered_product (μ : Measure Ω) [IsFiniteMeasure μ] {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hfg : MemLp (fun x => f x * g x) 2 μ) (a b : ℂ) :
    MemLp (fun x => (f x - a) * (g x - b)) 2 μ := by
  have h := ((hfg.sub (hg.const_mul a)).sub (hf.const_mul b)).add (memLp_const (a * b))
  apply (memLp_congr_ae (Filter.Eventually.of_forall (fun x => show
    ((f x * g x - a * g x) - b * f x) + a * b = (f x - a) * (g x - b) by ring))).mp
  exact h

theorem mean_square_sub_bound (μ : Measure Ω) {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ 2 * (∫ x, ‖f x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hi := (memLp_two_iff_integrable_sq_norm (hf.sub hg).aestronglyMeasurable).mp (hf.sub hg)
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hgi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have h := integral_mono hi ((hfi.const_mul 2).add (hgi.const_mul 2)) (fun x => norm_sub_sq_bound (f x) (g x))
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rwa [integral_add (hfi.const_mul 2) (hgi.const_mul 2), integral_const_mul, integral_const_mul] at h

theorem mean_square_centering_comparison (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F f : Ω → ℂ} (hF : MemLp F 2 μ) (hf : MemLp f 2 μ) (a : ℂ) :
    (∫ x, ‖F x - (f x - a)‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖F x - f x‖ ^ 2 ∂μ) + 2 * ‖a‖ ^ 2 := by
  have h := mean_square_sub_bound μ (hF.sub hf) (memLp_const (-a))
  simp only [Pi.sub_apply] at h
  have he (x : Ω) : (F x - f x) - -a = F x - (f x - a) := by ring
  simp_rw [he] at h
  simpa only [norm_neg, integral_const, probReal_univ, one_smul] using h

theorem mean_square_product_centering_bound (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hfg : MemLp (fun x => f x * g x) 2 μ) (a b : ℂ) :
    (∫ x, ‖(f x - a) * (g x - b) - f x * g x‖ ^ 2 ∂μ) ≤
      4 * (‖a‖ ^ 2 * (∫ x, ‖g x‖ ^ 2 ∂μ) + ‖b‖ ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂μ) + ‖a‖ ^ 2 * ‖b‖ ^ 2) := by
  have hcenter := memLp_centered_product μ hf hg hfg a b
  have hd := hcenter.sub hfg
  have hi := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hgi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hupper := (((hgi.const_mul (‖a‖ ^ 2)).add (hfi.const_mul (‖b‖ ^ 2))).add
    (integrable_const (‖a‖ ^ 2 * ‖b‖ ^ 2))).const_mul 4
  apply (integral_mono hi hupper (fun x => norm_centered_product_shift_sq (f x) (g x) a b)).trans_eq
  rw [integral_const_mul, integral_add' ((hgi.const_mul _).add (hfi.const_mul _)) (integrable_const _),
    integral_add' (hgi.const_mul _) (hfi.const_mul _), integral_const_mul, integral_const_mul]
  simp

theorem mean_square_centered_product_comparison (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F f g : Ω → ℂ} (hF : MemLp F 2 μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfg : MemLp (fun x => f x * g x) 2 μ) (a b : ℂ) :
    (∫ x, ‖F x - (f x - a) * (g x - b)‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖F x - f x * g x‖ ^ 2 ∂μ) +
        8 * (‖a‖ ^ 2 * (∫ x, ‖g x‖ ^ 2 ∂μ) + ‖b‖ ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂μ) + ‖a‖ ^ 2 * ‖b‖ ^ 2) := by
  have hc := memLp_centered_product μ hf hg hfg a b
  have h := mean_square_sub_bound μ (hF.sub hfg) (hc.sub hfg)
  simp only [Pi.sub_apply] at h
  have he (x : Ω) : (F x - f x * g x) - ((f x - a) * (g x - b) - f x * g x) =
      F x - (f x - a) * (g x - b) := by ring
  simp_rw [he] at h
  have hb := mean_square_product_centering_bound μ hf hg hfg a b
  linarith

end EllipticLaw
