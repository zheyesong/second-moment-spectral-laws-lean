module

public import EllipticLaw.Appendix.LawMixtures

/-! # Appendix A.5: mean-square cost of an independent small-probability replacement -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter

namespace EllipticLaw

variable {Ω : Type*} [MeasurableSpace Ω]

set_option backward.isDefEq.respectTransparency false

theorem memLp_norm_square_integrable {F : Type*} [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω → F} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

theorem replacement_mean_square_eq (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : ℝ≥0) {f : Ω → ℂ} (hf : Measurable f) (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    (∫ ω : Ω × Ω, ‖f ω.1 - f ω.2‖ ^ 2 ∂replacementCoupling μ ν p) =
      (p : ℝ) * ∫ ω : Ω × Ω, ‖f ω.1 - f ω.2‖ ^ 2 ∂μ.prod ν := by
  have hmeas : Measurable (fun ω : Ω × Ω => ‖f ω.1 - f ω.2‖ ^ 2) := by fun_prop
  have hprod := memLp_norm_square_integrable ((hfμ.comp_fst ν).sub (hfν.comp_snd μ))
  have hdiag : Integrable (fun ω : Ω × Ω => ‖f ω.1 - f ω.2‖ ^ 2)
      (Measure.map (fun x : Ω => (x, x)) μ) := by
    apply (integrable_map_measure hmeas.aestronglyMeasurable
      (show Measurable (fun x : Ω => (x, x)) from measurable_id.prodMk measurable_id).aemeasurable).mpr
    simpa only [Function.comp_def, sub_self, norm_zero, zero_pow two_ne_zero] using
      (integrable_const (0 : ℝ) : Integrable (fun _ : Ω => (0 : ℝ)) μ)
  rw [replacementCoupling, integral_add_measure hdiag.smul_measure_nnreal hprod.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_map (show Measurable (fun x : Ω => (x, x)) from
      measurable_id.prodMk measurable_id).aemeasurable hmeas.aestronglyMeasurable]
  simp [NNReal.smul_def, smul_eq_mul]

theorem independent_mean_square_bound (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℂ} (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    (∫ ω : Ω × Ω, ‖f ω.1 - f ω.2‖ ^ 2 ∂μ.prod ν) ≤
      2 * (∫ x, ‖f x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖f x‖ ^ 2 ∂ν) := by
  have hF := memLp_norm_square_integrable (hfμ.comp_fst ν)
  have hG := memLp_norm_square_integrable (hfν.comp_snd μ)
  have h := integral_mono (memLp_norm_square_integrable ((hfμ.comp_fst ν).sub (hfν.comp_snd μ)))
    ((hF.const_mul 2).add (hG.const_mul 2)) (fun ω => norm_sub_sq_bound (f ω.1) (f ω.2))
  rw [integral_add' (hF.const_mul 2) (hG.const_mul 2), integral_const_mul,
    integral_const_mul, integral_fun_fst (μ := μ) (ν := ν) (fun x => ‖f x‖ ^ 2),
    integral_fun_snd (μ := μ) (ν := ν) (fun x => ‖f x‖ ^ 2)] at h
  simpa only [probReal_univ, one_smul, Pi.sub_apply] using h

theorem replacement_mean_square_bound (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : ℝ≥0) {f : Ω → ℂ} (hf : Measurable f) (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    (∫ ω : Ω × Ω, ‖f ω.1 - f ω.2‖ ^ 2 ∂replacementCoupling μ ν p) ≤
      2 * (p : ℝ) * (∫ x, ‖f x‖ ^ 2 ∂μ) +
        2 * (p : ℝ) * (∫ x, ‖f x‖ ^ 2 ∂ν) := by
  rw [replacement_mean_square_eq μ ν p hf hfμ hfν]
  have h := mul_le_mul_of_nonneg_left (independent_mean_square_bound μ ν hfμ hfν) p.coe_nonneg
  nlinarith

theorem replacement_mean_square_tendsto_zero
    (μ ν : ℕ → Measure Ω) [∀ m, IsProbabilityMeasure (μ m)] [∀ m, IsProbabilityMeasure (ν m)]
    (p : ℕ → ℝ≥0) {f : Ω → ℂ} (hf : Measurable f)
    (hfμ : ∀ m, MemLp f 2 (μ m)) (hfν : ∀ m, MemLp f 2 (ν m))
    (hμ : Tendsto (fun m => (p m : ℝ) * ∫ x, ‖f x‖ ^ 2 ∂μ m) atTop (nhds 0))
    (hν : Tendsto (fun m => (p m : ℝ) * ∫ x, ‖f x‖ ^ 2 ∂ν m) atTop (nhds 0)) :
    Tendsto (fun m => ∫ ω : Ω × Ω, ‖f ω.1 - f ω.2‖ ^ 2
      ∂replacementCoupling (μ m) (ν m) (p m)) atTop (nhds 0) := by
  apply squeeze_zero (fun m => integral_nonneg (fun _ => sq_nonneg _))
    (fun m => replacement_mean_square_bound (μ m) (ν m) (p m) hf (hfμ m) (hfν m))
  have h := (hμ.const_mul 2).add (hν.const_mul 2)
  simpa only [mul_zero, add_zero, mul_assoc] using h

end EllipticLaw
