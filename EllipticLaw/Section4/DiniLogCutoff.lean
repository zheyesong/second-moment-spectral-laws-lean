module

public import EllipticLaw.Section4.ExponentialDiniSubstitution
public import EllipticLaw.Section4.IntegrableTailBound
public import EllipticLaw.Section4.ConcentrationProducts
public import EllipticLaw.Appendix.LogSmallBallConsequences

/-! # Dini concentration gives integrable logarithmic cutoff errors -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem logCutoffGap_integrable_dini_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℂ} (hF : Measurable F)
    (hD : HasDiniSmallBall (μ.map F)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (w : ℂ) :
    Integrable (fun x => logCutoffGap δ (F x - w)) μ ∧
      (∫ x, logCutoffGap δ (F x - w) ∂μ) ≤ diniEnvelope (μ.map F) δ := by
  let ν := μ.map F
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have ht (t : ℝ) (ht : 0 < t) :
      μ {x | t < logCutoffGap δ (F x - w)} ≤ ENNReal.ofReal (concentrationFunction ν (diniRadius δ t)) := by
    calc
      _ ≤ μ {x | ‖F x - w‖ ≤ diniRadius δ t} :=
        measure_mono (logCutoffGap_tail_subset (fun x => F x - w) hδ hδ1 ht)
      _ = ν {z | ‖z - w‖ ≤ diniRadius δ t} :=
        (Measure.map_apply (μ := μ) hF (show MeasurableSet {z : ℂ | ‖z - w‖ ≤ diniRadius δ t} by measurability)).symm
      _ ≤ _ := measure_le_ofReal_concentration ν _ w
  have hh := integrable_tail_bound μ ((logCutoffGap_measurable δ).comp (hF.sub_const w))
    (fun x => logCutoffGap_nonneg δ (F x - w)) (fun t => concentrationFunction ν (diniRadius δ t))
    (dini_exponentialTail_integrable ν hD hδ hδ1) (fun t => concentrationFunction_nonneg ν _) ht
  rw [integral_dini_exponentialTail ν hδ] at hh
  exact hh

theorem dini_log_norm_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℂ} (hF : Measurable F)
    (hLp : MemLp F 2 μ) (hD : HasDiniSmallBall (μ.map F)) :
    Integrable (fun x => Real.log ‖F x‖) μ := by
  have hh := logCutoffGap_integrable_dini_bound μ hF hD zero_lt_one le_rfl 0
  simp only [sub_zero] at hh
  apply ((hLp.integrable (by norm_num)).norm.add hh.1).mono' hF.norm.log.aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs, Pi.add_apply] using! abs_log_norm_le_norm_add_gap (F x)

end EllipticLaw.Section4
