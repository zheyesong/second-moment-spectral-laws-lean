module
public import EllipticLaw.Section4.FockBrownCompactSupport
public import EllipticLaw.Section4.RescaledZeroMeasurePressureCriterion

/-! # Permanent comparison with the full Brown law after a vanishing-cost rescaling -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockBrown_rescaling_pressure_distance_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (r c : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) (T : ℝ) :
    pressurePotentialDistance S a (fockBrownMeasure S hS a) T ≤
      pressurePotentialDistance (rescaleProfile S r c) a
        (fockBrownMeasure (rescaleProfile S r c) (rescaleProfile_nonneg S hS r c) a) T +
      rescalingCost r c * (volume : Measure ℂ).real (Metric.closedBall 0 T) := by
  let Q := rescaleProfile S r c
  let hQ := rescaleProfile_nonneg S hS r c
  let E := Metric.closedBall (0 : ℂ) T
  let ν := (fockBrownMeasure S hS a : Measure ℂ)
  let μ := (fockBrownMeasure Q hQ a : Measure ℂ)
  have hp := ((permanentPressure_integrableOn_ball S a hS (T + 1)).mono_set
    (Metric.closedBall_subset_ball (by linarith : T < T + 1))).sub
      (logmoment_measureLogPotential_local_integrable ν (fockBrownMeasure_logMoment S hS a) T)
  have hq := ((permanentPressure_integrableOn_ball Q a hQ (T + 1)).mono_set
    (Metric.closedBall_subset_ball (by linarith : T < T + 1))).sub
      (logmoment_measureLogPotential_local_integrable μ (fockBrownMeasure_logMoment Q hQ a) T)
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict E) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) T).measure_lt_top.ne
  have hb : ∀ᵐ z ∂((volume : Measure ℂ).restrict E),
      |permanentPressure S a z - measureLogPotential ν z| ≤
        |permanentPressure Q a z - measureLogPotential μ z| + rescalingCost r c := by
    filter_upwards [ae_restrict_of_ae (ae_diagonalActivity_pos a)] with z hz
    have hP := permanentPressure_rescaling_bounds S hS a (fun i => sub_ne_zero.mp (norm_ne_zero_iff.mp (sq_pos_iff.mp (hz i)))) r c hr hc
    have hU := fockBrownMeasure_rescaling_bounds S hS a z hz r c hr hc
    have hC : rescalingTotal r c / (2 * Fintype.card ι : ℝ) = rescalingCost r c / 2 := by
      unfold rescalingCost
      ring
    rw [hC] at hU
    change 0 ≤ permanentPressure S a z - permanentPressure Q a z ∧
      permanentPressure S a z - permanentPressure Q a z ≤ rescalingCost r c / 2 at hP
    change 0 ≤ measureLogPotential ν z - measureLogPotential μ z ∧
      measureLogPotential ν z - measureLogPotential μ z ≤ rescalingCost r c / 2 at hU
    have ht := abs_sub_le (permanentPressure S a z) (permanentPressure Q a z) (measureLogPotential ν z)
    have hd : |(permanentPressure S a z - measureLogPotential ν z) -
        (permanentPressure Q a z - measureLogPotential μ z)| ≤ rescalingCost r c := by
      apply abs_le.mpr
      constructor <;> linarith [rescalingCost_nonneg r c hr hc]
    have hh := abs_add_le ((permanentPressure S a z - measureLogPotential ν z) -
      (permanentPressure Q a z - measureLogPotential μ z)) (permanentPressure Q a z - measureLogPotential μ z)
    rw [sub_add_cancel] at hh
    linarith
  change Integrable (fun z => permanentPressure S a z - measureLogPotential ν z) ((volume : Measure ℂ).restrict E) at hp
  change Integrable (fun z => permanentPressure Q a z - measureLogPotential μ z) ((volume : Measure ℂ).restrict E) at hq
  have hh := integral_mono_ae hp.abs (hq.abs.add (integrable_const (rescalingCost r c))) hb
  change (∫ z in E, |permanentPressure S a z - measureLogPotential ν z|) ≤
    ∫ z in E, (|permanentPressure Q a z - measureLogPotential μ z| + rescalingCost r c) at hh
  rw [integral_add hq.abs (integrable_const _), integral_const, smul_eq_mul, mul_comm] at hh
  change (∫ z in E, |permanentPressure S a z - measureLogPotential ν z|) ≤
    (∫ z in E, |permanentPressure Q a z - measureLogPotential μ z|) + rescalingCost r c * (volume : Measure ℂ).real E
  simpa only [Measure.real, Measure.restrict_apply_univ] using hh

theorem rescaled_permanentPressure_fockBrown_tendsto (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (T : ℝ) :
    Tendsto (fun n => pressurePotentialDistance (S.S n) (a n)
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n)) T) atTop (nhds 0) := by
  have hScaled := permanentPressure_fockBrown_tendsto (S.rescale r c) hDiff
    (row_tails_imply_bounded_log_row_average _ hRows) a T
  have hUpper := hScaled.add (hCost.mul_const ((volume : Measure ℂ).real (Metric.closedBall 0 T)))
  apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _))
    (fun n => fockBrown_rescaling_pressure_distance_bound (S.S n) (S.nonneg n) (a n)
      (r n) (c n) (hr n) (hc n) T)
  simpa only [GeneralProfileSequence.rescale, zero_mul, add_zero] using hUpper

end EllipticLaw.Section4
