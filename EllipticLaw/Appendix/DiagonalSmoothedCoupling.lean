module

public import EllipticLaw.Appendix.DiagonalSmoothedTruncation

/-! # Appendix A.5: direct coupling to the smoothed diagonal law -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def DiagonalLaw.smoothedTruncationCoupling (D : DiagonalLaw) (m : ℕ) : Measure (Coordinates D.dim × Coordinates D.dim) :=
  replaceSecondCoupling (centeredRedrawCoupling D.law (D.truncationSet m)) D.law
    (uniformCube D.dim (D.smoothingRadius m)) (smoothingProbability m (D.smoothingRadius m))

theorem DiagonalLaw.smoothedTruncationCoupling_fst (D : DiagonalLaw) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) :
    Measure.map Prod.fst (D.smoothedTruncationCoupling m) = D.law := by
  have := uniformCube_probability D.dim (D.smoothingRadius_pos m)
  exact replaceSecondCoupling_fst _ _ _ _ (smoothingProbability_le_one _ _)
    (centeredRedrawCoupling_fst D.law (D.truncationSet m) (D.truncationSet_measurable m) hm)

theorem DiagonalLaw.smoothedTruncationCoupling_snd (D : DiagonalLaw) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) :
    Measure.map Prod.snd (D.smoothedTruncationCoupling m) = D.smoothedTruncationLaw m := by
  have := uniformCube_probability D.dim (D.smoothingRadius_pos m)
  exact replaceSecondCoupling_snd _ _ _ _ _
    (centeredRedrawCoupling_snd D.law (D.truncationSet m) (D.truncationSet_measurable m) hm)

theorem DiagonalLaw.centeredRedraw_linear_error_tendsto (D : DiagonalLaw)
    (L : Coordinates D.dim →L[ℝ] ℂ) (hL : (∫ x, L x ∂D.law) = 0) :
    Tendsto (fun m => ∫ ω : Coordinates D.dim × Coordinates D.dim, ‖L ω.1 - L ω.2‖ ^ 2
      ∂centeredRedrawCoupling D.law (D.truncationSet m)) atTop (nhds 0) := by
  have h := EllipticLaw.centered_redraw_error_tendsto D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover (D.memLp_coordinates.continuousLinearMap_comp L) hL
  apply h.congr'
  filter_upwards [exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover] with m hm
  exact (centeredRedrawCoupling_linear_error_eq D.law (D.truncationSet m) (D.truncationSet_measurable m)
    hm D.memLp_coordinates L).symm

theorem DiagonalLaw.smoothedCoupling_linear_error_tendsto (D : DiagonalLaw)
    (L : Coordinates D.dim →L[ℝ] ℂ) (hL : (∫ x, L x ∂D.law) = 0) :
    Tendsto (fun m => ∫ ω : Coordinates D.dim × Coordinates D.dim, ‖L ω.1 - L ω.2‖ ^ 2
      ∂D.smoothedTruncationCoupling m) atTop (nhds 0) := by
  let : ∀ m, IsProbabilityMeasure (uniformCube D.dim (D.smoothingRadius m)) :=
    fun m => uniformCube_probability _ (D.smoothingRadius_pos m)
  have hpos := exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover
  apply replaceSecondCoupling_mean_square_tendsto D.law
    (fun m => centeredRedrawCoupling D.law (D.truncationSet m)) D.centeredTruncationLaw
    (fun m => uniformCube D.dim (D.smoothingRadius m))
    (fun m => smoothingProbability m (D.smoothingRadius m))
    (Filter.Eventually.of_forall (fun m => smoothingProbability_le_one m (D.smoothingRadius m)))
    (smoothingProbability_tendsto_zero _) _ _ (D.memLp_coordinates.continuousLinearMap_comp L) _
    (fun m => uniformCube_linear_memLp L (D.smoothingRadius_pos m))
    (D.centeredRedraw_linear_error_tendsto L hL) (smoothing_cube_linear_contribution_tendsto_zero L _ D.smoothingRadius_pos)
  · exact hpos.mono (fun m hm => centeredRedrawCoupling_fst D.law _ (D.truncationSet_measurable m) hm)
  · exact hpos.mono (fun m hm => centeredRedrawCoupling_snd D.law _ (D.truncationSet_measurable m) hm)
  · exact hpos.mono (fun m hm => (D.centeredTruncation_memLp m hm).continuousLinearMap_comp L)

theorem DiagonalLaw.smoothedCoupling_label_error_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => ∫ ω : Coordinates D.dim × Coordinates D.dim, ‖D.label ω.1 - D.label ω.2‖ ^ 2
      ∂D.smoothedTruncationCoupling m) atTop (nhds 0) :=
  D.smoothedCoupling_linear_error_tendsto D.label.toContinuousLinearMap D.centered

end EllipticLaw
