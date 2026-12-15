module

public import EllipticLaw.Section5.FixedHeightLogMomentTransfer
public import EllipticLaw.Section5.PlaneWeightMomentTransfer
public import EllipticLaw.Section5.BoundedPointwiseLocalL1

/-! # Tree-coefficient agreement passes to fixed-height logarithms in local L1 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem tree_fixedHeight_local_difference_tendsto (S T : GeneralProfileSequence)
    (hSymS : ∀ n i j, S.S n i j = S.S n j i) (hSymT : ∀ n i j, T.S n i j = T.S n j i)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRowsS : ∀ n i, (∑ j, S.S n i j) ≤ M) (hColsS : ∀ n j, (∑ i, S.S n i j) ≤ M)
    (hRowsT : ∀ n i, (∑ j, T.S n i j) ≤ M) (hColsT : ∀ n j, (∑ i, T.S n i j) ≤ M)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (ha : ∀ n i, ‖a n i‖ ≤ A)
    (hTree : ∀ t : MarkedPlaneTree, Tendsto (fun n => markedPlaneWeight t (S.S n) (a n) -
      markedPlaneWeight t (T.S n) (a n)) atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) (R : ℝ) :
    Tendsto (fun n => planarLocalDistance (fockRegularizedLogPotential (S.S n) (a n) η)
      (fockRegularizedLogPotential (T.S n) (a n) η) R) atTop (nhds 0) := by
  have hMeas (n : ℕ) : Measurable (fun z => fockRegularizedLogPotential (S.S n) (a n) η z -
      fockRegularizedLogPotential (T.S n) (a n) η z) :=
    (fockRegularizedLogPotential_continuous (S.S n) (S.nonneg n) (a n) hη).measurable.sub
      (fockRegularizedLogPotential_continuous (T.S n) (T.nonneg n) (a n) hη).measurable
  have hPoint (z : ℂ) := fixedHeight_log_difference_of_moments S T hM hA
    hRowsS hColsS hRowsT hColsT a ha hη z
    (squared_modulus_moment_difference_of_tree_errors S T hSymS hSymT a hTree η z)
  have hBound : ∀ r : ℝ, ∃ C : ℝ, ∀ n z, z ∈ Metric.closedBall (0 : ℂ) r →
      |fockRegularizedLogPotential (S.S n) (a n) η z -
        fockRegularizedLogPotential (T.S n) (a n) η z| ≤ C := by
    intro r
    let C := (|Real.log (η ^ 2)| +
      |Real.log ((A + 2 * Real.sqrt M + max r 0) ^ 2 + η ^ 2)|) / 2
    refine ⟨2 * C, ?_⟩
    intro n z hz
    have hS := fockRegularizedLogPotential_uniform_disk_bound (S.S n) (S.nonneg n)
      hM hA (hRowsS n) (hColsS n) (a n) (ha n) hη r hz
    have hT := fockRegularizedLogPotential_uniform_disk_bound (T.S n) (T.nonneg n)
      hM hA (hRowsT n) (hColsT n) (a n) (ha n) hη r hz
    exact (abs_sub _ _).trans (by dsimp [C]; linarith)
  have h := (bounded_pointwise_limit_local_L1 _ (fun _ => 0) hMeas hPoint hBound).2 R
  simpa only [planarLocalDistance, sub_zero] using h

end EllipticLaw.Section5
