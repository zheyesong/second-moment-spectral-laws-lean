module

public import EllipticLaw.Section5.SymmetricFixedHeightLocalLimit
public import EllipticLaw.Section5.RegularizedClusterLimits
public import EllipticLaw.Section5.BoundedDiagonalMeanSquare

/-! # The symmetric marked-tree criterion gives actual Brown weak convergence -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem symmetric_markedTree_brown_weak_limit (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hMarked : MarkedTreeWeightConvergence S a) (hSym : ∀ n i j, S.S n i j = S.S n j i)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M) (hCols : ∀ n j, (∑ i, S.S n i j) ≤ M)
    (ha : ∀ n i, ‖a n i‖ ≤ A) :
    ∃ ν : ProbabilityMeasure ℂ, Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n))
      atTop (nhds ν) := by
  refine weak_limit_of_regularized_local_limits
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n))
    (fun n => fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n))
    (fockBrownMeasures_uniform_log_tails S hDiff (bounded_profile_rows_imply_log_tails S hM hRows)
      a (bounded_diagonal_mean_square a hA ha))
    (fun η n => fockRegularizedLogPotential (S.S n) (a n) η) ?_ ?_
    (fun R => (volume.real (Metric.closedBall (0 : ℂ) R) + planarInverseExcessConstant) / 2) ?_
  · intro η hη n R
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (fockRegularizedLogPotential_continuous (S.S n) (S.nonneg n) (a n) hη).continuousOn
  · intro η hη
    exact symmetric_fixedHeight_local_limit S a hMarked hSym hM hA hRows hCols ha hη
  · intro η hη n R
    exact symmetric_regularization_brown_local_error (S.S n) (S.nonneg n) (hSym n) (a n) R hη

end EllipticLaw.Section5
