module

public import EllipticLaw.Appendix.MixtureError

/-! # Appendix A.5: replace the second marginal of an existing coupling -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory MeasureTheory.Measure Filter

namespace EllipticLaw

variable {Ω : Type*} [MeasurableSpace Ω]

set_option backward.isDefEq.respectTransparency false

def replaceSecondCoupling (π : Measure (Ω × Ω)) (μ η : Measure Ω) (p : ℝ≥0) : Measure (Ω × Ω) :=
  lawMixture π (μ.prod η) p

theorem replaceSecondCoupling_fst (π : Measure (Ω × Ω)) (μ η : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (p : ℝ≥0) (hp : p ≤ 1)
    (hπ : Measure.map Prod.fst π = μ) :
    Measure.map Prod.fst (replaceSecondCoupling π μ η p) = μ := by
  rw [replaceSecondCoupling, lawMixture, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_smul _ measurable_fst.aemeasurable,
    hπ, (measurePreserving_fst (μ := μ) (ν := η)).map_eq,
    ← add_smul, tsub_add_cancel_of_le hp, one_smul]

theorem replaceSecondCoupling_snd (π : Measure (Ω × Ω)) (μ ν η : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (p : ℝ≥0)
    (hπ : Measure.map Prod.snd π = ν) :
    Measure.map Prod.snd (replaceSecondCoupling π μ η p) = lawMixture ν η p := by
  rw [replaceSecondCoupling, lawMixture, Measure.map_add _ _ measurable_snd,
    Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_smul _ measurable_snd.aemeasurable,
    hπ, (measurePreserving_snd (μ := μ) (ν := η)).map_eq]
  rfl

theorem replaceSecondCoupling_mean_square_bound (π : Measure (Ω × Ω)) (μ ν η : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (p : ℝ≥0) (hp : p ≤ 1)
    (hπfst : Measure.map Prod.fst π = μ) (hπsnd : Measure.map Prod.snd π = ν)
    {f : Ω → ℂ} (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) (hfη : MemLp f 2 η) :
    (∫ ω : Ω × Ω, ‖f ω.1 - f ω.2‖ ^ 2 ∂replaceSecondCoupling π μ η p) ≤
      (∫ ω : Ω × Ω, ‖f ω.1 - f ω.2‖ ^ 2 ∂π) +
        2 * (p : ℝ) * (∫ x, ‖f x‖ ^ 2 ∂μ) + 2 * (p : ℝ) * (∫ x, ‖f x‖ ^ 2 ∂η) := by
  have hF := hfμ.comp_measurePreserving (show MeasurePreserving Prod.fst π μ from ⟨measurable_fst, hπfst⟩)
  have hG := hfν.comp_measurePreserving (show MeasurePreserving Prod.snd π ν from ⟨measurable_snd, hπsnd⟩)
  have hi := memLp_norm_square_integrable (hF.sub hG)
  have hj := memLp_norm_square_integrable ((hfμ.comp_fst η).sub (hfη.comp_snd μ))
  have hi' : Integrable (fun ω : Ω × Ω => ‖f ω.1 - f ω.2‖ ^ 2) π := by
    simpa only [Pi.sub_apply, Function.comp_def] using hi
  have hj' : Integrable (fun ω : Ω × Ω => ‖f ω.1 - f ω.2‖ ^ 2) (μ.prod η) := by
    simpa only [Pi.sub_apply] using hj
  rw [replaceSecondCoupling, integral_lawMixture_real_coefficients π (μ.prod η) p hp hi' hj']
  simp only [smul_eq_mul]
  have hprod := independent_mean_square_bound μ η hfμ hfη
  have hprod' := mul_le_mul_of_nonneg_left hprod p.coe_nonneg
  have hbase : 0 ≤ ∫ ω : Ω × Ω, ‖f ω.1 - f ω.2‖ ^ 2 ∂π := integral_nonneg (fun _ => sq_nonneg _)
  nlinarith [p.coe_nonneg]


theorem replaceSecondCoupling_mean_square_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : ℕ → Measure (Ω × Ω)) (ν η : ℕ → Measure Ω) [∀ m, IsProbabilityMeasure (η m)]
    (p : ℕ → ℝ≥0) (hp : ∀ᶠ m in atTop, p m ≤ 1)
    (hp0 : Tendsto (fun m => (p m : ℝ)) atTop (nhds 0))
    (hπfst : ∀ᶠ m in atTop, Measure.map Prod.fst (π m) = μ)
    (hπsnd : ∀ᶠ m in atTop, Measure.map Prod.snd (π m) = ν m)
    {f : Ω → ℂ} (hfμ : MemLp f 2 μ)
    (hfν : ∀ᶠ m in atTop, MemLp f 2 (ν m)) (hfη : ∀ m, MemLp f 2 (η m))
    (hbase : Tendsto (fun m => ∫ ω : Ω × Ω, ‖f ω.1 - f ω.2‖ ^ 2 ∂π m) atTop (nhds 0))
    (hcube : Tendsto (fun m => (p m : ℝ) * ∫ x, ‖f x‖ ^ 2 ∂η m) atTop (nhds 0)) :
    Tendsto (fun m => ∫ ω : Ω × Ω, ‖f ω.1 - f ω.2‖ ^ 2
      ∂replaceSecondCoupling (π m) μ (η m) (p m)) atTop (nhds 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => integral_nonneg (fun _ => sq_nonneg _)))
    (by
      filter_upwards [hπfst, hπsnd, hfν, hp] with m hfst hsnd hfm hpm
      exact replaceSecondCoupling_mean_square_bound (π m) μ (ν m) (η m) (p m) hpm
        hfst hsnd hfμ hfm (hfη m))
  have h := (hbase.add ((hp0.mul_const (∫ x, ‖f x‖ ^ 2 ∂μ)).const_mul 2)).add (hcube.const_mul 2)
  simpa only [zero_mul, mul_zero, zero_add, add_zero, mul_assoc] using h

end EllipticLaw
