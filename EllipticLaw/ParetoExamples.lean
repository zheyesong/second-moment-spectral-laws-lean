module

public import EllipticLaw.Appendix.StandardizedParetoLaw
public import EllipticLaw.Appendix.EllipseAreaMap
public import EllipticLaw.CanonicalMatrixSequence

/-! # Circular laws with infinite individual fourth moments

The pair and diagonal entries are independent centered, variance-one Pareto
variables of shape three. Their densities are bounded and the pair mixed second
moment is one, while both individual fourth moments are infinite.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def paretoPairLaw : PairLaw := standardizedParetoScalarLaw.toPairLaw

def paretoDiagonalLaw : DiagonalLaw := standardizedParetoScalarLaw.toDiagonalLaw

theorem paretoPairLaw_tau : paretoPairLaw.tau = 0 := standardizedParetoScalarLaw.toPairLaw_tau

theorem paretoPairLaw_kappa : paretoPairLaw.kappa = 0 := standardizedParetoScalarLaw.toPairLaw_kappa

theorem paretoPairLaw_mixed_secondMoment :
    (∫ x, ‖paretoPairLaw.U x * paretoPairLaw.V x‖ ^ 2 ∂paretoPairLaw.law) = 1 :=
  standardizedParetoScalarLaw.coordinatePair_mixed_secondMoment

theorem paretoPairLaw_U_fourth_not_integrable :
    ¬ Integrable (fun x => ‖paretoPairLaw.U x‖ ^ 4) paretoPairLaw.law :=
  standardizedParetoScalarLaw.coordinateLabel_fourth_not_integrable
    standardizedParetoThreeLaw_fourth_not_integrable 2 0

theorem paretoPairLaw_V_fourth_not_integrable :
    ¬ Integrable (fun x => ‖paretoPairLaw.V x‖ ^ 4) paretoPairLaw.law :=
  standardizedParetoScalarLaw.coordinateLabel_fourth_not_integrable
    standardizedParetoThreeLaw_fourth_not_integrable 2 1

theorem paretoDiagonalLaw_fourth_not_integrable :
    ¬ Integrable (fun x => ‖paretoDiagonalLaw.label x‖ ^ 4) paretoDiagonalLaw.law :=
  standardizedParetoScalarLaw.coordinateLabel_fourth_not_integrable
    standardizedParetoThreeLaw_fourth_not_integrable 1 0

theorem paretoPairLaw_U_fourthMoment_infinite :
    (∫⁻ x, ENNReal.ofReal (‖paretoPairLaw.U x‖ ^ 4) ∂paretoPairLaw.law) = ∞ :=
  standardizedParetoScalarLaw.coordinateLabel_fourth_lintegral_top
    standardizedParetoThreeLaw_fourth_not_integrable 2 0

theorem paretoPairLaw_V_fourthMoment_infinite :
    (∫⁻ x, ENNReal.ofReal (‖paretoPairLaw.V x‖ ^ 4) ∂paretoPairLaw.law) = ∞ :=
  standardizedParetoScalarLaw.coordinateLabel_fourth_lintegral_top
    standardizedParetoThreeLaw_fourth_not_integrable 2 1

theorem paretoDiagonalLaw_fourthMoment_infinite :
    (∫⁻ x, ENNReal.ofReal (‖paretoDiagonalLaw.label x‖ ^ 4) ∂paretoDiagonalLaw.law) = ∞ :=
  standardizedParetoScalarLaw.coordinateLabel_fourth_lintegral_top
    standardizedParetoThreeLaw_fourth_not_integrable 1 0

theorem ellipticMeasure_zero_eq_unitDisk : ellipticMeasure 0 = diskProbabilityMeasure 1 := by
  have hstretch : (ellipseStretch 0 : ℂ → ℂ) = id := by
    funext z
    apply Complex.ext <;> simp
  have hh := ellipse_measure_map_disk (ρ := 0) (by norm_num) (by norm_num)
  rw [hstretch, Measure.map_id] at hh
  have he : ellipticMeasure 0 = horizontalEllipticMeasure 0 := by
    simp [ellipticMeasure, Complex.arg_zero]
  exact he.trans hh.symm

theorem pareto_almostSure_circularLaw (S : ProfileSequence) :
    ∀ᵐ ω ∂sequenceSampleMeasure paretoPairLaw paretoDiagonalLaw,
      ∀ f : BoundedContinuousFunction ℂ ℝ,
        Tendsto (fun n => ∫ z, f z ∂empiricalEigenvalueMeasure
          (canonicalMatrixSequence paretoPairLaw paretoDiagonalLaw S n ω))
          atTop (nhds (∫ z, f z ∂diskProbabilityMeasure 1)) := by
  simpa only [paretoPairLaw_tau, ellipticMeasure_zero_eq_unitDisk] using
    canonical_almostSure_ellipticLaw_proved paretoPairLaw paretoDiagonalLaw S

theorem pareto_mean_boundedLipschitz_circularLaw (S : ProfileSequence) :
    Tendsto (fun n => ∫ ω,
      boundedLipschitzDist (empiricalEigenvalueMeasure
        (reciprocalMatrix paretoPairLaw paretoDiagonalLaw (S.S n) ω))
        (diskProbabilityMeasure 1) ∂sampleMeasure paretoPairLaw paretoDiagonalLaw (n + 1))
      atTop (nhds 0) := by
  simpa only [paretoPairLaw_tau, ellipticMeasure_zero_eq_unitDisk] using
    canonical_mean_boundedLipschitz_ellipticLaw_proved paretoPairLaw paretoDiagonalLaw S

end EllipticLaw
