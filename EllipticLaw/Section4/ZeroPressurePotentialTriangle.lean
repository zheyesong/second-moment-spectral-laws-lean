module

public import EllipticLaw.Section4.CutoffTightness
public import EllipticLaw.Section4.LocalPressureTriangle
public import EllipticLaw.Section4.PlanarPermanentIntegrability

/-! # From pressure comparison to the actual zero-measure potential error -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem normalizedPhaseLog_local_integrable (w : PermutationPhases ι) (a : ι → ℂ)
    (Y : Matrix ι ι ℂ) (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)]
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) E) : IntegrableOn (normalizedPhaseLog w a Y) E := by
  have hm : Measurable (normalizedPhaseLog w a Y) :=
    (normalizedPhaseLog_joint_measurable w a).comp (measurable_const.prodMk measurable_id)
  exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (normalizedPhaseLog_local_square_bound w a Y E hz2).1).integrable (by norm_num)

theorem localPotentialDistance_zeroMeasure_eq (w : PermutationPhases ι) (a : ι → ℂ)
    (Y : Matrix ι ι ℂ) (ν : Measure ℂ) (T : ℝ) :
    localPotentialDistance (zeroMeasure w a Y) ν T = ∫ z in Metric.closedBall (0 : ℂ) T,
      |normalizedPhaseLog w a Y z - measureLogPotential ν z| := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_normalizedLogPolynomial_eq_zeroMeasure_potential w a Y)] with z hz
  change |(∫ v, Real.log ‖z - v‖ ∂zeroMeasure w a Y) - measureLogPotential ν z| = _
  rw [← hz]
  rfl

theorem localPotentialDistance_random_zeroMeasure_measurable {Ω : Type*} [MeasurableSpace Ω]
    (w : PermutationPhases ι) (a : ι → ℂ) {X : Ω → Matrix ι ι ℂ} (hX : Measurable X)
    (ν : Measure ℂ) [SFinite ν] (T : ℝ) :
    Measurable (fun ω => localPotentialDistance (zeroMeasure w a (X ω)) ν T) := by
  have hm : Measurable (fun p : Ω × ℂ =>
      |normalizedPhaseLog w a (X p.1) p.2 - measureLogPotential ν p.2|) :=
    ((normalizedPhaseLog_random_joint_measurable w a hX).sub
      ((measureLogPotential_measurable ν).comp measurable_snd)).abs
  have hi : Measurable (fun ω => ∫ z in Metric.closedBall (0 : ℂ) T,
      |normalizedPhaseLog w a (X ω) z - measureLogPotential ν z|) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  simpa only [localPotentialDistance_zeroMeasure_eq] using! hi

theorem zero_pressure_potential_triangle (w : PermutationPhases ι) (S : Profile ι)
    (a : ι → ℂ) (Y : Matrix ι ι ℂ) (hS : ∀ i j, 0 ≤ S i j)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] {C : ℝ} (hC : ∀ᵐ v ∂ν, ‖v‖ ≤ C) (T : ℝ) :
    IntegrableOn (fun z => |normalizedPhaseLog w a Y z - permanentPressure S a z|)
      (Metric.closedBall (0 : ℂ) T) ∧
    IntegrableOn (fun z => |permanentPressure S a z - measureLogPotential ν z|)
      (Metric.closedBall (0 : ℂ) T) ∧
    localPotentialDistance (zeroMeasure w a Y) ν T ≤
      (∫ z in Metric.closedBall (0 : ℂ) T, |normalizedPhaseLog w a Y z - permanentPressure S a z|) +
        ∫ z in Metric.closedBall (0 : ℂ) T, |permanentPressure S a z - measureLogPotential ν z| := by
  let E := Metric.closedBall (0 : ℂ) T
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict E) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) T).measure_lt_top.ne
  have hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) E :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hU := normalizedPhaseLog_local_integrable w a Y E hz2
  have hP : IntegrableOn (permanentPressure S a) E :=
    (permanentPressure_integrableOn_ball S a hS (T + 1)).mono_set
      (Metric.closedBall_subset_ball (by linarith))
  have hV := compact_measureLogPotential_local_integrable ν hC T
  have hm : Measurable (fun z => normalizedPhaseLog w a Y z - permanentPressure S a z) :=
    ((normalizedPhaseLog_joint_measurable w a).comp (measurable_const.prodMk measurable_id)).sub
      (permanentPressure_measurable S a)
  have hh := local_pressure_triangle ((volume : Measure ℂ).restrict E)
    (normalizedPhaseLog w a Y) (permanentPressure S a) (measureLogPotential ν)
    (hU.sub hV).abs (hP.sub hV).abs hm
  refine ⟨hh.1, (hP.sub hV).abs, ?_⟩
  rw [localPotentialDistance_zeroMeasure_eq]
  exact hh.2

end EllipticLaw.Section4
