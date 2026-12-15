module

public import EllipticLaw.Section5.TreeBrownPotentialTransfer
public import EllipticLaw.Section5.BoundedDiagonalMeanSquare

/-! # Limiting tree coefficients determine the symmetric Brown weak limit -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem symmetric_tree_brown_limit_unique (S T : GeneralProfileSequence)
    (hSymS : ∀ n i j, S.S n i j = S.S n j i) (hSymT : ∀ n i j, T.S n i j = T.S n j i)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRowsS : ∀ n i, (∑ j, S.S n i j) ≤ M) (hColsS : ∀ n j, (∑ i, S.S n i j) ≤ M)
    (hRowsT : ∀ n i, (∑ j, T.S n i j) ≤ M) (hColsT : ∀ n j, (∑ i, T.S n i j) ≤ M)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (ha : ∀ n i, ‖a n i‖ ≤ A)
    (hTree : ∀ t : MarkedPlaneTree, Tendsto (fun n => markedPlaneWeight t (S.S n) (a n) -
      markedPlaneWeight t (T.S n) (a n)) atTop (nhds 0))
    (ν κ : ProbabilityMeasure ℂ)
    (hν : Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν))
    (hκ : Tendsto (fun n => fockBrownMeasure (T.S n) (T.nonneg n) (a n)) atTop (nhds κ)) : ν = κ := by
  let μS := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)
  let μT := fun n => fockBrownMeasure (T.S n) (T.nonneg n) (a n)
  have hCross : Tendsto (fun n => boundedLipschitzDist (μS n : Measure ℂ) (μT n : Measure ℂ)) atTop (nhds 0) := by
    apply logmoment_boundedLipschitzDist_tendsto_zero_of_local_potential_distance
      (fun n => (μS n : Measure ℂ)) (fun n => (μT n : Measure ℂ))
      (fun n => fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n))
      (fun n => fockBrownMeasure_logMoment (T.S n) (T.nonneg n) (a n))
    · exact tree_brown_potential_difference_tendsto S T hSymS hSymT hM hA
        hRowsS hColsS hRowsT hColsT a ha hTree
    · exact uniformCutoffTight_of_weak_tendsto hκ
  apply tendsto_nhds_unique hν
  apply weak_tendsto_of_boundedLipschitzDist_tendsto_zero
  apply squeeze_zero (fun n => boundedLipschitzDist_nonneg _ _)
    (fun n => boundedLipschitzDist_triangle (μS n : Measure ℂ) (μT n : Measure ℂ) (κ : Measure ℂ))
  simpa only [add_zero] using hCross.add (boundedLipschitzDist_tendsto_zero_of_weak hκ)

end EllipticLaw.Section5
