module

public import EllipticLaw.Section4.MeanZeroPotentialTriangle
public import EllipticLaw.Section4.LogMomentMeanComparison
public import EllipticLaw.Section4.LocalPotentialRadius

/-! # Zero-potential comparison under finite positive logarithmic moments -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem logmoment_zero_pressure_potential_triangle (w : PermutationPhases ι) (S : Profile ι)
    (a : ι → ℂ) (Y : Matrix ι ι ℂ) (hS : ∀ i j, 0 ≤ S i j)
    (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν) (T : ℝ) :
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
  have hV := logmoment_measureLogPotential_local_integrable ν hLog T
  have hm : Measurable (fun z => normalizedPhaseLog w a Y z - permanentPressure S a z) :=
    ((normalizedPhaseLog_joint_measurable w a).comp (measurable_const.prodMk measurable_id)).sub
      (permanentPressure_measurable S a)
  have hh := local_pressure_triangle ((volume : Measure ℂ).restrict E)
    (normalizedPhaseLog w a Y) (permanentPressure S a) (measureLogPotential ν)
    (hU.sub hV).abs (hP.sub hV).abs hm
  refine ⟨hh.1, (hP.sub hV).abs, ?_⟩
  rw [localPotentialDistance_zeroMeasure_eq]
  exact hh.2


omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem logmoment_mean_localPotentialDistance_zeroMeasure_bound (L : EntryLaw) {n : ℕ}
    (w : PermutationPhases (Fin (n + 1))) (S : Profile (Fin (n + 1))) (a : Fin (n + 1) → ℂ)
    (hS : ∀ i j, 0 ≤ S i j)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : Measurable X)
    (hlaw : Measure.map X m = Measure.map (randomMatrix S) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν) (T : ℝ)
    (hCanon : Integrable (phaseLogPressureError w S a)
      ((sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))).prod
        ((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)))) :
    Integrable (fun ω => localPotentialDistance (zeroMeasure w a (X ω)) ν T) m ∧
    (∫ ω, localPotentialDistance (zeroMeasure w a (X ω)) ν T ∂m) ≤
      localLogPressureError L.toCenteredUnitLaw w S a (Metric.closedBall (0 : ℂ) T) +
        ∫ z in Metric.closedBall (0 : ℂ) T, |permanentPressure S a z - measureLogPotential ν z| := by
  let E := Metric.closedBall (0 : ℂ) T
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict E) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) T).measure_lt_top.ne
  let D := ∫ z in E, |permanentPressure S a z - measureLogPotential ν z|
  have hMarg := matrix_pressure_error_marginal L w S a m X hX hlaw E hCanon
  have hMajor : Integrable (fun ω => (∫ z in E, matrixPhasePressureError w S a X (ω, z)) + D) m :=
    hMarg.1.integral_prod_left.add (integrable_const _)
  have hBound (ω : Ω) : localPotentialDistance (zeroMeasure w a (X ω)) ν T ≤
      (∫ z in E, matrixPhasePressureError w S a X (ω, z)) + D :=
    (logmoment_zero_pressure_potential_triangle w S a (X ω) hS ν hLog T).2.2
  have hi : Integrable (fun ω => localPotentialDistance (zeroMeasure w a (X ω)) ν T) m :=
    hMajor.mono_nonneg
      (localPotentialDistance_random_zeroMeasure_measurable w a hX ν T).aestronglyMeasurable
      (ae_of_all _ (fun ω => localPotentialDistance_nonneg _ _ _)) (ae_of_all _ hBound)
  refine ⟨hi, ?_⟩
  have hh := integral_mono hi hMajor hBound
  rw [integral_add hMarg.1.integral_prod_left (integrable_const _), integral_const,
    probReal_univ, one_smul, hMarg.2] at hh
  exact hh


end EllipticLaw.Section4
