module

public import EllipticLaw.Section4.FockPermanentComparison
public import EllipticLaw.Section4.LogMomentPotentialUniqueness
public import EllipticLaw.Section4.LogPotentialDistributionalLaplacian
public import EllipticLaw.Section4.PressureZeroMeasureComparison

/-! # The Brown logarithmic-potential characterization for the concrete Fock model

The potential in this predicate is the limit of actual CFC trace-logs. The
predicate does not assert existence. Existence of a probability measure with
this characterization remains an explicit obligation; uniqueness and the
resulting permanent comparison are proved below.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff Distributions
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

structure IsFockBrownMeasure (S : Profile ι) (a : ι → ℂ) (ν : ProbabilityMeasure ℂ) : Prop where
  logMoment : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (ν : Measure ℂ)
  potential : fockZeroHeightLogPotentialRepresentative S a =ᵐ[(volume : Measure ℂ)] measureLogPotential ν

theorem IsFockBrownMeasure.unique {S : Profile ι} {a : ι → ℂ} {μ ν : ProbabilityMeasure ℂ}
    (hμ : IsFockBrownMeasure S a μ) (hν : IsFockBrownMeasure S a ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  exact logmoment_measure_eq_of_ae_potential_eq (μ : Measure ℂ) (ν : Measure ℂ)
    hμ.logMoment hν.logMoment (hμ.potential.symm.trans hν.potential)

theorem IsFockBrownMeasure.distributional_laplacian {S : Profile ι} {a : ι → ℂ}
    {ν : ProbabilityMeasure ℂ} (hν : IsFockBrownMeasure S a ν) :
    planarDistributionLaplacian (planeFunctionDistribution (fockZeroHeightLogPotentialRepresentative S a)) =
      (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) :=
  logPotential_ae_distributional_laplacian ν hν.logMoment _ hν.potential

theorem IsFockBrownMeasure.pressurePotentialDistance_eq {S : Profile ι} {a : ι → ℂ}
    {ν : ProbabilityMeasure ℂ} (hν : IsFockBrownMeasure S a ν) (T : ℝ) :
    pressurePotentialDistance S a ν T =
      planarLocalDistance (permanentPressure S a) (fockZeroHeightLogPotentialRepresentative S a) T := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hν.potential] with z hz
  rw [hz]

theorem pressurePotentialDistance_fockBrown_tendsto (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (ν : ℕ → ProbabilityMeasure ℂ)
    (hν : ∀ n, IsFockBrownMeasure (S.S n) (a n) (ν n)) (T : ℝ) :
    Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0) := by
  have he (n : ℕ) := (hν n).pressurePotentialDistance_eq T
  simp_rw [he]
  exact planarLocalDistance_permanent_fock_tendsto S hS hlog a T

end EllipticLaw.Section4
