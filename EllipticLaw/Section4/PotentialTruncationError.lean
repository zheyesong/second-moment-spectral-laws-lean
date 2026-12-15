module

public import EllipticLaw.Section4.PlanarTruncationGap

/-! # The two uniform error terms for local logarithmic-potential truncation -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem ae_measure_log_kernel_off_diagonal (ν : Measure ℂ) [SFinite ν] :
    ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ w ∂ν, z - w ≠ 0 := by
  apply (Measure.ae_ae_comm (μ := ν) (ν := (volume : Measure ℂ))
    (p := fun w z : ℂ => z - w ≠ 0) (by measurability)).mp
  apply ae_of_all
  intro w
  filter_upwards [Measure.ae_ne (volume : Measure ℂ) w] with z hz
  exact sub_ne_zero.mpr hz

theorem potential_truncation_local_error (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 1 ≤ r)
    (T : ℝ) (hTr : T ≤ r) :
    IntegrableOn (fun z => |measureLogPotential ν z - truncatedLogPotential ν δ r z|)
      (Metric.closedBall (0 : ℂ) T) ∧
    (∫ z in Metric.closedBall (0 : ℂ) T, |measureLogPotential ν z - truncatedLogPotential ν δ r z|) ≤
      Real.pi * δ ^ 2 / 2 +
        ((volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) T)) * ∫ w, logarithmicTailKernel r w ∂ν := by
  let E := Metric.closedBall (0 : ℂ) T
  let m := (volume : Measure ℂ).restrict E
  letI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  let G := fun z : ℂ => ∫ w, logCutoffGap δ (z - w) ∂ν
  let L := ∫ w, logarithmicTailKernel r w ∂ν
  have hGap := measure_planar_logCutoffGap_local_bound ν hδ hδ1 E
  have hTail := logarithmicTailKernel_integrable ν hLog hr
  have hMajor : Integrable (fun z => G z + L) m := hGap.1.add (integrable_const L)
  have hm : Measurable (fun z => |measureLogPotential ν z - truncatedLogPotential ν δ r z|) :=
    ((measureLogPotential_measurable ν).sub (truncatedLogPotential_measurable ν δ r)).abs
  have hPoint : ∀ᵐ z ∂m, |measureLogPotential ν z - truncatedLogPotential ν δ r z| ≤ G z + L := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (logmoment_measure_log_integrable_ae ν hLog),
      ae_restrict_of_ae (measure_planar_logCutoffGap_prod_bound ν hδ hδ1).1.prod_left_ae,
      ae_restrict_of_ae (ae_measure_log_kernel_off_diagonal ν)] with z hz hzi hgi hne
    have hzn : ‖z‖ ≤ r := (by simpa only [E, Metric.mem_closedBall, dist_zero_right] using! hz : ‖z‖ ≤ T).trans hTr
    have hti := truncatedLogKernel_integrable ν hδ hδ1 hr z
    have hmi : Integrable (fun w => logCutoffGap δ (z - w) + logarithmicTailKernel r w) ν := hgi.add hTail
    have hh := integral_mono_ae (hzi.sub hti).abs hmi (hne.mono (fun w hw =>
      truncatedLogKernel_error_bound hδ hδ1 hr z w hzn hw))
    change (∫ w, |Real.log ‖z - w‖ - truncatedLogKernel δ r (z - w)| ∂ν) ≤ _ at hh
    change _ ≤ ∫ w, (logCutoffGap δ (z - w) + logarithmicTailKernel r w) ∂ν at hh
    rw [integral_add hgi hTail] at hh
    change |(∫ w, Real.log ‖z - w‖ ∂ν) - ∫ w, truncatedLogKernel δ r (z - w) ∂ν| ≤ _
    rw [← integral_sub hzi hti]
    have hn := norm_integral_le_integral_norm (fun w => Real.log ‖z - w‖ - truncatedLogKernel δ r (z - w)) (μ := ν)
    simp only [Real.norm_eq_abs] at hn
    exact hn.trans hh
  have hi : Integrable (fun z => |measureLogPotential ν z - truncatedLogPotential ν δ r z|) m :=
    hMajor.mono_nonneg hm.aestronglyMeasurable (ae_of_all m (fun z => abs_nonneg _)) hPoint
  refine ⟨hi, ?_⟩
  have hh := integral_mono_ae hi hMajor hPoint
  change _ ≤ ∫ z, (G z + L) ∂m at hh
  rw [integral_add hGap.1 (integrable_const L), integral_const, smul_eq_mul] at hh
  have hMass : m.real Set.univ = (volume : Measure ℂ).real E := by
    simp only [m, Measure.real, Measure.restrict_apply_univ]
  rw [hMass] at hh
  exact hh.trans (add_le_add hGap.2 (le_refl _))

end EllipticLaw.Section4
