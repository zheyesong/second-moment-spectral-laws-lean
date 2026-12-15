module

public import EllipticLaw.Section4.PlanarPermanentIntegrability
public import EllipticLaw.Section4.ActivityFloorComparison
public import EllipticLaw.Appendix.DiskProbabilityMeasure

/-! # The planar positive-excess estimate with the constants in (4.34) -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def localPositiveDysonError (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j) (R : ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : ℂ) R, positiveDysonPressureExcess S a hS z

theorem localPositiveDysonError_nonneg (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (R : ℝ) : 0 ≤ localPositiveDysonError S a hS R :=
  integral_nonneg (fun z => positiveDysonPressureExcess_nonneg S a hS z)

theorem localPositiveDysonError_floor_bound (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) {R t ε : ℝ} (hR : 0 ≤ R) (ht : 0 < t) (ht1 : t ≤ 1)
    (hpoint : ∀ᵐ z ∂(volume : Measure ℂ), positiveDysonPressureExcess S a hS z ≤
      ε / 2 + activityFloorAverage a t z) :
    localPositiveDysonError S a hS R ≤ Real.pi * R ^ 2 * (ε / 2) + Real.pi * t / 2 := by
  let E := Metric.ball (0 : ℂ) R
  have hconst : IntegrableOn (fun _ : ℂ => ε / 2) E :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R) continuous_const.continuousOn).mono_set Metric.ball_subset_closedBall
  have hfloor := activityFloorAverage_local_bound a ht ht1 E
  have hh := integral_mono_ae (positiveDysonPressureExcess_integrableOn_ball S a hS R)
    (hconst.add hfloor.1) (ae_restrict_of_ae hpoint)
  change localPositiveDysonError S a hS R ≤ ∫ z in E, ε / 2 + activityFloorAverage a t z at hh
  rw [integral_add hconst hfloor.1, integral_const] at hh
  have hvol : ((volume : Measure ℂ).restrict E).real Set.univ = Real.pi * R ^ 2 := by
    rw [Measure.real_def, Measure.restrict_apply_univ, complex_volume_ball_eq_ofReal hR,
      ENNReal.toReal_ofReal (by positivity)]
  change localPositiveDysonError S a hS R ≤
    ((volume : Measure ℂ).restrict E).real Set.univ * (ε / 2) + ∫ z in E, activityFloorAverage a t z at hh
  rw [hvol] at hh
  linarith [hfloor.2]

theorem uniform_localPositiveDysonError_floor_bound (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {R t ε : ℝ} (hR : 0 ≤ R) (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (a : Fin (n + 1) → ℂ),
      localPositiveDysonError (S.S n) a (S.nonneg n) R ≤ Real.pi * R ^ 2 * (ε / 2) + Real.pi * t / 2 := by
  filter_upwards [uniform_permanent_dyson_pointwise_upper S hS hlog ht hε] with n hn
  intro a
  exact localPositiveDysonError_floor_bound (S.S n) a (S.nonneg n) hR ht ht1 (hn a)

end EllipticLaw.Section4
