module

public import EllipticLaw.Appendix.EuclideanLogSobolev
public import EllipticLaw.Appendix.EntropyMeasureComparison

/-! # Appendix A.5: bounded density perturbations preserve the C1 log-Sobolev inequality -/

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem continuous_ae_abs_bounded_of_ae_norm_le {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) {B : ℝ} (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B)
    {f : E → ℝ} (hf : Continuous f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, |f x| ≤ M := by
  let K := Metric.closedBall (0 : E) B
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) B)
  obtain ⟨M, hM0, hM⟩ := continuous_compact_real_bound
    (hf.comp (show Continuous (Subtype.val : K → E) from continuous_subtype_val))
  refine ⟨M, hM0, ?_⟩
  filter_upwards [hs] with x hx
  have hxK : x ∈ K := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
  simpa only [Function.comp_def] using! hM ⟨x, hxK⟩

theorem continuous_integrable_of_ae_norm_le {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {B : ℝ} (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) {f : E → ℝ} (hf : Continuous f) : Integrable f μ := by
  let K := Metric.closedBall (0 : E) B
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) B)
  obtain ⟨M, _, hM⟩ := continuous_compact_real_bound (hf.comp (show Continuous (Subtype.val : K → E) from continuous_subtype_val))
  apply (integrable_const M).mono' hf.measurable.aestronglyMeasurable
  filter_upwards [hs] with x hx
  have hxK : x ∈ K := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
  simpa only [Real.norm_eq_abs, Function.comp_def] using! hM ⟨x, hxK⟩

theorem HasLogSobolev.mono_constant {d : ℕ} {μ : Measure (Coordinates d)} {C D : ℝ}
    (h : HasLogSobolev μ C) (hCD : C ≤ D) : HasLogSobolev μ D := by
  refine ⟨h.1.trans hCD, fun f hf => ?_⟩
  exact (h.2 f hf).trans (mul_le_mul_of_nonneg_right hCD (integral_nonneg (fun _ => sq_nonneg _)))

theorem HasLogSobolev.bounded_perturbation {d : ℕ}
    (μ ν : Measure (Coordinates d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c D : ℝ≥0) (hc : 0 < c) (hlo : c • ν ≤ μ) (hhi : μ ≤ D • ν)
    {B C : ℝ} (hs : ∀ᵐ x ∂ν, ‖x‖ ≤ B) (hLSI : HasLogSobolev ν C) :
    HasLogSobolev μ (((D : ℝ) / (c : ℝ)) * C) := by
  have hsμ : ∀ᵐ x ∂μ, ‖x‖ ≤ B := ae_mono hhi (ae_smul_measure hs D)
  refine ⟨mul_nonneg (div_nonneg D.coe_nonneg c.coe_nonneg) hLSI.1, ?_⟩
  intro f hf
  have hsq : Continuous (fun x => f x ^ 2) := hf.continuous.pow 2
  have hlog : Continuous (fun x => f x ^ 2 * Real.log (f x ^ 2)) := Real.continuous_mul_log.comp hsq
  have he : Continuous (fun x => ‖fderiv ℝ f x‖ ^ 2) := (hf.continuous_fderiv (by norm_num)).norm.pow 2
  exact entropy_energy_bounded_perturbation μ ν c D hc hlo hhi
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (continuous_integrable_of_ae_norm_le μ hsμ hsq) (continuous_integrable_of_ae_norm_le ν hs hsq)
    (continuous_integrable_of_ae_norm_le μ hsμ hlog) (continuous_integrable_of_ae_norm_le ν hs hlog)
    (continuous_integrable_of_ae_norm_le μ hsμ he) hLSI.1 (hLSI.2 f hf)

end EllipticLaw
