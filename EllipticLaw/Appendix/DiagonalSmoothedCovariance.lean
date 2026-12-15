module

public import EllipticLaw.Appendix.DiagonalSmoothedTruncation

/-! # Appendix A.5: operator-norm covariance convergence for the diagonal approximation -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem DiagonalLaw.smoothedTruncation_covariance_entry_tendsto (D : DiagonalLaw) (i j : Fin D.dim) :
    Tendsto (fun m => coordinateCovariance (D.smoothedTruncationLaw m) i j) atTop
      (nhds (coordinateCovariance D.law i j)) := by
  apply lawMixture_integral_tendsto D.centeredTruncationLaw
    (fun m => uniformCube D.dim (D.smoothingRadius m))
    (fun m => smoothingProbability m (D.smoothingRadius m)) (Filter.Eventually.of_forall (fun m => smoothingProbability_le_one m (D.smoothingRadius m)))
  · filter_upwards [exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
      D.truncationSet_monotone D.truncationSet_cover] with m hm
    have hi := (D.centeredTruncation_memLp m hm).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hj := (D.centeredTruncation_memLp m hm).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
    exact hi.integrable_mul hj
  · apply Filter.Eventually.of_forall
    intro m
    have hi := (uniformCube_memLp D.dim (D.smoothingRadius_pos m)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hj := (uniformCube_memLp D.dim (D.smoothingRadius_pos m)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
    exact hi.integrable_mul hj
  · exact D.centeredTruncation_covariance_entry_tendsto i j
  · exact smoothingProbability_tendsto_zero _
  · exact smoothing_cube_coordinateProduct_contribution_tendsto_zero _ D.smoothingRadius_pos i j

theorem DiagonalLaw.smoothedTruncation_covariance_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => coordinateCovariance (D.smoothedTruncationLaw m)) atTop (nhds (coordinateCovariance D.law)) :=
  tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => D.smoothedTruncation_covariance_entry_tendsto i j))

theorem DiagonalLaw.smoothedTruncation_covariance_error_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => matrixEntryError (coordinateCovariance (D.smoothedTruncationLaw m))
      (coordinateCovariance D.law)) atTop (nhds 0) := by
  have hc : Continuous (fun A : Matrix (Fin D.dim) (Fin D.dim) ℝ => matrixEntryError A (coordinateCovariance D.law)) := by
    unfold matrixEntryError
    fun_prop
  have h := hc.continuousAt.tendsto.comp D.smoothedTruncation_covariance_tendsto
  simpa only [Function.comp_def, matrixEntryError, sub_self, abs_zero, Finset.sum_const_zero] using h

theorem DiagonalLaw.smoothedTruncation_covariance_operator_error_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => covarianceOperatorError (coordinateCovariance (D.smoothedTruncationLaw m))
      (coordinateCovariance D.law)) atTop (nhds 0) := by
  have h := (covarianceOperatorError_continuous (coordinateCovariance D.law)).continuousAt.tendsto.comp
    D.smoothedTruncation_covariance_tendsto
  simpa only [Function.comp_def, covarianceOperatorError, sub_self, map_zero, norm_zero] using h

end EllipticLaw
