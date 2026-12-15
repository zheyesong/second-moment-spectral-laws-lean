module

public import EllipticLaw.Section4.TruncatedLogKernel

/-! # The uniform planar cost of lower logarithmic truncation -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem planar_logCutoffGap_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (w : ℂ) :
    Integrable (fun z => logCutoffGap δ (z - w)) (volume : Measure ℂ) ∧
      (∫ z : ℂ, logCutoffGap δ (z - w)) ≤ Real.pi * δ ^ 2 / 2 := by
  simpa only [Real.rpow_two] using!
    (planar_sub_smallBall w).logCutoffGap_integrable_bound
      (measurable_id.sub measurable_const) Real.pi_pos.le (by norm_num : (0 : ℝ) < 2) hδ hδ1

theorem measure_planar_logCutoffGap_prod_bound (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun p : ℂ × ℂ => logCutoffGap δ (p.2 - p.1)) (ν.prod (volume : Measure ℂ)) ∧
      (∫ p : ℂ × ℂ, logCutoffGap δ (p.2 - p.1) ∂ν.prod (volume : Measure ℂ)) ≤ Real.pi * δ ^ 2 / 2 := by
  have hh := integrable_nonnegative_prod_of_integrable_fiber_bound ν (volume : Measure ℂ)
    ((logCutoffGap_measurable δ).comp (measurable_snd.sub measurable_fst))
    (fun _ => logCutoffGap_nonneg _ _) (fun _ => Real.pi * δ ^ 2 / 2) (integrable_const _)
    (ae_of_all ν (planar_logCutoffGap_bound hδ hδ1))
  simpa only [integral_const, probReal_univ, one_smul] using! hh

theorem measure_planar_logCutoffGap_local_bound (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (E : Set ℂ) :
    IntegrableOn (fun z : ℂ => ∫ w, logCutoffGap δ (z - w) ∂ν) E ∧
      (∫ z in E, ∫ w, logCutoffGap δ (z - w) ∂ν) ≤ Real.pi * δ ^ 2 / 2 := by
  have hh := measure_planar_logCutoffGap_prod_bound ν hδ hδ1
  have hi := hh.1.integral_prod_right
  refine ⟨hi.integrableOn, ?_⟩
  calc
    _ ≤ ∫ z : ℂ, ∫ w, logCutoffGap δ (z - w) ∂ν :=
      integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun z => integral_nonneg (fun w => logCutoffGap_nonneg δ (z - w)))) hi
    _ = ∫ p : ℂ × ℂ, logCutoffGap δ (p.2 - p.1) ∂ν.prod (volume : Measure ℂ) :=
      (integral_prod_symm _ hh.1).symm
    _ ≤ _ := hh.2

end EllipticLaw.Section4
