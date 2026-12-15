module

public import EllipticLaw.Appendix.BoundedPairApproximation

/-! # Appendix A.5: centered diagonal truncations and covariance convergence -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem DiagonalLaw.truncated_coordinate_mean_tendsto (D : DiagonalLaw) (i : Fin D.dim) :
    Tendsto (fun m => ∫ x : Coordinates D.dim, x i ∂cond D.law (D.truncationSet m)) atTop (nhds 0) := by
  have h := conditional_integral_exhaustion_tendsto D.law D.truncationSet
    D.truncationSet_measurable D.truncationSet_monotone D.truncationSet_cover
    ((D.memLp_realCoordinate i).integrable (by norm_num))
  rwa [D.centered_realCoordinate i] at h

theorem DiagonalLaw.truncated_coordinateProduct_tendsto (D : DiagonalLaw) (i j : Fin D.dim) :
    Tendsto (fun m => ∫ x : Coordinates D.dim, x i * x j ∂cond D.law (D.truncationSet m))
      atTop (nhds (∫ x : Coordinates D.dim, x i * x j ∂D.law)) :=
  conditional_integral_exhaustion_tendsto D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover (D.integrable_realCoordinateProduct i j)

theorem DiagonalLaw.centeredTruncation_memLp (D : DiagonalLaw) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) :
    MemLp (fun x : Coordinates D.dim => x) 2 (D.centeredTruncationLaw m) := by
  have := cond_isProbabilityMeasure (μ := D.law) hm
  exact centeredCoordinateLaw_memLp _ (memLp_cond_of_memLp D.law (D.truncationSet m) hm D.memLp_coordinates)

theorem DiagonalLaw.centeredTruncation_centered (D : DiagonalLaw) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) :
    (∫ x : Coordinates D.dim, x ∂D.centeredTruncationLaw m) = 0 := by
  have := cond_isProbabilityMeasure (μ := D.law) hm
  exact centeredCoordinateLaw_centered _ (memLp_cond_of_memLp D.law (D.truncationSet m) hm D.memLp_coordinates)

theorem DiagonalLaw.centeredTruncation_covariance_entry_tendsto (D : DiagonalLaw) (i j : Fin D.dim) :
    Tendsto (fun m => coordinateCovariance (D.centeredTruncationLaw m) i j) atTop
      (nhds (coordinateCovariance D.law i j)) := by
  have h := (D.truncated_coordinateProduct_tendsto i j).sub
    ((D.truncated_coordinate_mean_tendsto i).mul (D.truncated_coordinate_mean_tendsto j))
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover] with m hm
  have := cond_isProbabilityMeasure (μ := D.law) hm
  have hμ := memLp_cond_of_memLp D.law (D.truncationSet m) hm D.memLp_coordinates
  have he := centeredCoordinateLaw_covariance (cond D.law (D.truncationSet m)) hμ i j
  rw [coordinateMean_apply _ hμ i, coordinateMean_apply _ hμ j] at he
  exact he.symm

theorem DiagonalLaw.centeredTruncation_covariance_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => coordinateCovariance (D.centeredTruncationLaw m)) atTop
      (nhds (coordinateCovariance D.law)) :=
  tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => D.centeredTruncation_covariance_entry_tendsto i j))

theorem DiagonalLaw.centeredTruncation_covariance_error_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => matrixEntryError (coordinateCovariance (D.centeredTruncationLaw m))
      (coordinateCovariance D.law)) atTop (nhds 0) := by
  have hc : Continuous (fun A : Matrix (Fin D.dim) (Fin D.dim) ℝ =>
      matrixEntryError A (coordinateCovariance D.law)) := by
    unfold matrixEntryError
    fun_prop
  have h := hc.continuousAt.tendsto.comp D.centeredTruncation_covariance_tendsto
  simpa only [Function.comp_def, matrixEntryError, sub_self, abs_zero, Finset.sum_const_zero] using h

end EllipticLaw
