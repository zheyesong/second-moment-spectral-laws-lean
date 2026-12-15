module

public import EllipticLaw.Section5.TreeRegularizedLogLocalTransfer
public import EllipticLaw.Section5.LocalL1LimitBounds

/-! # Tree-coefficient agreement preserves symmetric Brown potentials in local L1 -/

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

theorem tree_brown_potential_difference_tendsto (S T : GeneralProfileSequence)
    (hSymS : ∀ n i j, S.S n i j = S.S n j i) (hSymT : ∀ n i j, T.S n i j = T.S n j i)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRowsS : ∀ n i, (∑ j, S.S n i j) ≤ M) (hColsS : ∀ n j, (∑ i, S.S n i j) ≤ M)
    (hRowsT : ∀ n i, (∑ j, T.S n i j) ≤ M) (hColsT : ∀ n j, (∑ i, T.S n i j) ≤ M)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (ha : ∀ n i, ‖a n i‖ ≤ A)
    (hTree : ∀ t : MarkedPlaneTree, Tendsto (fun n => markedPlaneWeight t (S.S n) (a n) -
      markedPlaneWeight t (T.S n) (a n)) atTop (nhds 0))
    (R : ℝ) : Tendsto (fun n => planarLocalDistance
      (measureLogPotential (fockBrownMeasure (S.S n) (S.nonneg n) (a n)))
      (measureLogPotential (fockBrownMeasure (T.S n) (T.nonneg n) (a n))) R) atTop (nhds 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall (fun n => hb.trans_le (planarLocalDistance_nonneg _ _ _))
  · intro ε hε
    let C := (volume.real (Metric.closedBall (0 : ℂ) R) + planarInverseExcessConstant) / 2
    let η := ε / (8 * (|C| + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    have hηSmall : η * C ≤ ε / 8 := by
      have hEq : η * (|C| + 1) = ε / 8 := by dsimp [η]; field_simp
      nlinarith [le_abs_self C, abs_nonneg C]
    have hFixed := tree_fixedHeight_local_difference_tendsto S T hSymS hSymT hM hA
      hRowsS hColsS hRowsT hColsT a ha hTree hη R
    filter_upwards [hFixed.eventually (eventually_lt_nhds (show 0 < ε / 2 by positivity))] with n hn
    let μS := fockBrownMeasure (S.S n) (S.nonneg n) (a n)
    let μT := fockBrownMeasure (T.S n) (T.nonneg n) (a n)
    let US := fockRegularizedLogPotential (S.S n) (a n) η
    let UT := fockRegularizedLogPotential (T.S n) (a n) η
    have hPS := logmoment_measureLogPotential_local_integrable (μS : Measure ℂ)
      (fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)) R
    have hPT := logmoment_measureLogPotential_local_integrable (μT : Measure ℂ)
      (fockBrownMeasure_logMoment (T.S n) (T.nonneg n) (a n)) R
    have hUS : IntegrableOn US (Metric.closedBall (0 : ℂ) R) :=
      ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
        (fockRegularizedLogPotential_continuous (S.S n) (S.nonneg n) (a n) hη).continuousOn
    have hUT : IntegrableOn UT (Metric.closedBall (0 : ℂ) R) :=
      ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
        (fockRegularizedLogPotential_continuous (T.S n) (T.nonneg n) (a n) hη).continuousOn
    have h1 := planarLocalDistance_triangle R hPS hUS hPT
    have h2 := planarLocalDistance_triangle R hUS hUT hPT
    rw [planarLocalDistance_symm (measureLogPotential μS) US] at h1
    have hES := symmetric_regularization_brown_local_error (S.S n) (S.nonneg n) (hSymS n) (a n) R hη
    have hET := symmetric_regularization_brown_local_error (T.S n) (T.nonneg n) (hSymT n) (a n) R hη
    change planarLocalDistance US (measureLogPotential μS) R ≤ η * C at hES
    change planarLocalDistance UT (measureLogPotential μT) R ≤ η * C at hET
    change planarLocalDistance US UT R < ε / 2 at hn
    change planarLocalDistance (measureLogPotential μS) (measureLogPotential μT) R < ε
    linarith

end EllipticLaw.Section5
