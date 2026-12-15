module

public import EllipticLaw.Appendix.SmoothedTruncation
public import EllipticLaw.Appendix.UniformCubeCovariance

/-! # Appendix A.5: the cube-smoothed covariance still converges to the original one -/

@[expose] public section

noncomputable section
open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem smoothing_cube_coordinateProduct_contribution_tendsto_zero {d : ℕ}
    (R : ℕ → ℝ≥0) (hR : ∀ m, 0 < (R m : ℝ)) (i j : Fin d) :
    Tendsto (fun m => (smoothingProbability m (R m) : ℝ) *
      coordinateCovariance (uniformCube d (R m)) i j) atTop (nhds 0) := by
  by_cases hij : i = j
  · subst j
    have hsq : Tendsto (fun m => (smoothingProbability m (R m) : ℝ) * (R m : ℝ) ^ 2) atTop (nhds 0) := by
      apply smoothingProbability_absorbs_fourth_moments R _ (C := 1) (fun _ => sq_nonneg _)
      intro m
      nlinarith [sq_nonneg ((R m : ℝ) ^ 2 - 1), sq_nonneg (R m : ℝ)]
    have h := hsq.div_const 3
    simpa only [uniformCube_covariance d (hR _), Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, mul_div_assoc, zero_div] using h
  · have he : (fun m => (smoothingProbability m (R m) : ℝ) *
        coordinateCovariance (uniformCube d (R m)) i j) = (fun _ => 0) := by
      funext m
      rw [uniformCube_covariance d (hR m), Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, mul_zero]
    rw [he]
    exact tendsto_const_nhds

theorem PairLaw.smoothedTruncation_covariance_entry_tendsto (P : PairLaw) (i j : Fin P.dim) :
    Tendsto (fun m => coordinateCovariance (P.smoothedTruncationLaw m) i j) atTop
      (nhds (coordinateCovariance P.law i j)) := by
  apply lawMixture_integral_tendsto P.centeredTruncationLaw
    (fun m => uniformCube P.dim (P.smoothingRadius m))
    (fun m => smoothingProbability m (P.smoothingRadius m)) (Filter.Eventually.of_forall (fun m => smoothingProbability_le_one m (P.smoothingRadius m)))
  · filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
      P.truncationSet_monotone P.truncationSet_cover] with m hm
    have hi := (P.centeredTruncation_memLp m hm).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hj := (P.centeredTruncation_memLp m hm).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
    exact hi.integrable_mul hj
  · apply Filter.Eventually.of_forall
    intro m
    have hi := (uniformCube_memLp P.dim (P.smoothingRadius_pos m)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hj := (uniformCube_memLp P.dim (P.smoothingRadius_pos m)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
    exact hi.integrable_mul hj
  · exact P.centeredTruncation_covariance_entry_tendsto i j
  · exact smoothingProbability_tendsto_zero _
  · exact smoothing_cube_coordinateProduct_contribution_tendsto_zero _ P.smoothingRadius_pos i j

theorem PairLaw.smoothedTruncation_covariance_tendsto (P : PairLaw) :
    Tendsto (fun m => coordinateCovariance (P.smoothedTruncationLaw m)) atTop (nhds (coordinateCovariance P.law)) :=
  tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => P.smoothedTruncation_covariance_entry_tendsto i j))

theorem PairLaw.smoothedTruncation_covariance_error_tendsto (P : PairLaw) :
    Tendsto (fun m => matrixEntryError (coordinateCovariance (P.smoothedTruncationLaw m))
      (coordinateCovariance P.law)) atTop (nhds 0) := by
  have hc : Continuous (fun A : Matrix (Fin P.dim) (Fin P.dim) ℝ => matrixEntryError A (coordinateCovariance P.law)) := by
    unfold matrixEntryError
    fun_prop
  have h := hc.continuousAt.tendsto.comp P.smoothedTruncation_covariance_tendsto
  simpa only [Function.comp_def, matrixEntryError, sub_self, abs_zero, Finset.sum_const_zero] using h

end EllipticLaw
