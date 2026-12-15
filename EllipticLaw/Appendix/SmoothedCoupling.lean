module

public import EllipticLaw.Appendix.SmoothedTruncation
public import EllipticLaw.Appendix.CenteredRedrawCoupling
public import EllipticLaw.Appendix.CouplingReplacement

/-! # Appendix A.5: a direct coupling of the original pair and its cube-smoothed truncation -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.smoothedTruncationCoupling (P : PairLaw) (m : ℕ) : Measure (Coordinates P.dim × Coordinates P.dim) :=
  replaceSecondCoupling (centeredRedrawCoupling P.law (P.truncationSet m)) P.law
    (uniformCube P.dim (P.smoothingRadius m)) (smoothingProbability m (P.smoothingRadius m))

theorem PairLaw.smoothedTruncationCoupling_fst (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    Measure.map Prod.fst (P.smoothedTruncationCoupling m) = P.law := by
  have := uniformCube_probability P.dim (P.smoothingRadius_pos m)
  exact replaceSecondCoupling_fst _ _ _ _ (smoothingProbability_le_one _ _)
    (centeredRedrawCoupling_fst P.law (P.truncationSet m) (P.truncationSet_measurable m) hm)

theorem PairLaw.smoothedTruncationCoupling_snd (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    Measure.map Prod.snd (P.smoothedTruncationCoupling m) = P.smoothedTruncationLaw m := by
  have := uniformCube_probability P.dim (P.smoothingRadius_pos m)
  exact replaceSecondCoupling_snd _ _ _ _ _
    (centeredRedrawCoupling_snd P.law (P.truncationSet m) (P.truncationSet_measurable m) hm)

theorem PairLaw.centeredRedraw_linear_error_tendsto (P : PairLaw)
    (L : Coordinates P.dim →L[ℝ] ℂ) (hL : (∫ x, L x ∂P.law) = 0) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖L ω.1 - L ω.2‖ ^ 2
      ∂centeredRedrawCoupling P.law (P.truncationSet m)) atTop (nhds 0) := by
  have h := centered_redraw_error_tendsto P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover (P.memLp_coordinates.continuousLinearMap_comp L) hL
  apply h.congr'
  filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover] with m hm
  exact (centeredRedrawCoupling_linear_error_eq P.law (P.truncationSet m) (P.truncationSet_measurable m)
    hm P.memLp_coordinates L).symm

theorem PairLaw.centeredRedraw_UV_error_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖P.U ω.1 * P.V ω.1 - P.U ω.2 * P.V ω.2‖ ^ 2
      ∂centeredRedrawCoupling P.law (P.truncationSet m)) atTop (nhds 0) := by
  apply P.centered_redraw_UV_error_tendsto.congr'
  filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover] with m hm
  exact (centeredRedrawCoupling_product_error_eq P.law (P.truncationSet m) (P.truncationSet_measurable m)
    hm P.memLp_coordinates P.U.toContinuousLinearMap P.V.toContinuousLinearMap).symm

set_option maxHeartbeats 1000000 in
theorem PairLaw.smoothedCoupling_linear_error_tendsto (P : PairLaw)
    (L : Coordinates P.dim →L[ℝ] ℂ) (hL : (∫ x, L x ∂P.law) = 0) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖L ω.1 - L ω.2‖ ^ 2
      ∂P.smoothedTruncationCoupling m) atTop (nhds 0) := by
  let : ∀ m, IsProbabilityMeasure (uniformCube P.dim (P.smoothingRadius m)) :=
    fun m => uniformCube_probability _ (P.smoothingRadius_pos m)
  have hpos := exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover
  apply replaceSecondCoupling_mean_square_tendsto P.law
    (fun m => centeredRedrawCoupling P.law (P.truncationSet m)) P.centeredTruncationLaw
    (fun m => uniformCube P.dim (P.smoothingRadius m))
    (fun m => smoothingProbability m (P.smoothingRadius m))
    (Filter.Eventually.of_forall (fun m => smoothingProbability_le_one m (P.smoothingRadius m)))
    (smoothingProbability_tendsto_zero _) _ _ (P.memLp_coordinates.continuousLinearMap_comp L) _
    (fun m => uniformCube_linear_memLp L (P.smoothingRadius_pos m))
    (P.centeredRedraw_linear_error_tendsto L hL) (smoothing_cube_linear_contribution_tendsto_zero L _ P.smoothingRadius_pos)
  · exact hpos.mono (fun m hm => centeredRedrawCoupling_fst P.law _ (P.truncationSet_measurable m) hm)
  · exact hpos.mono (fun m hm => centeredRedrawCoupling_snd P.law _ (P.truncationSet_measurable m) hm)
  · exact hpos.mono (fun m hm => (P.centeredTruncation_memLp m hm).continuousLinearMap_comp L)

theorem PairLaw.smoothedCoupling_U_error_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.U ω.1 - P.U ω.2‖ ^ 2
      ∂P.smoothedTruncationCoupling m) atTop (nhds 0) :=
  P.smoothedCoupling_linear_error_tendsto P.U.toContinuousLinearMap P.centered_U

theorem PairLaw.smoothedCoupling_V_error_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.V ω.1 - P.V ω.2‖ ^ 2
      ∂P.smoothedTruncationCoupling m) atTop (nhds 0) :=
  P.smoothedCoupling_linear_error_tendsto P.V.toContinuousLinearMap P.centered_V

set_option maxHeartbeats 1000000 in
theorem PairLaw.smoothedCoupling_UV_error_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖P.U ω.1 * P.V ω.1 - P.U ω.2 * P.V ω.2‖ ^ 2
      ∂P.smoothedTruncationCoupling m) atTop (nhds 0) := by
  let : ∀ m, IsProbabilityMeasure (uniformCube P.dim (P.smoothingRadius m)) :=
    fun m => uniformCube_probability _ (P.smoothingRadius_pos m)
  have hpos := exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover
  apply replaceSecondCoupling_mean_square_tendsto P.law
    (fun m => centeredRedrawCoupling P.law (P.truncationSet m)) P.centeredTruncationLaw
    (fun m => uniformCube P.dim (P.smoothingRadius m))
    (fun m => smoothingProbability m (P.smoothingRadius m))
    (Filter.Eventually.of_forall (fun m => smoothingProbability_le_one m (P.smoothingRadius m)))
    (smoothingProbability_tendsto_zero _) _ _ P.memLp_UV _
    (fun m => uniformCube_product_memLp P.U.toContinuousLinearMap P.V.toContinuousLinearMap (P.smoothingRadius_pos m))
    P.centeredRedraw_UV_error_tendsto
    (smoothing_cube_product_contribution_tendsto_zero P.U.toContinuousLinearMap P.V.toContinuousLinearMap _ P.smoothingRadius_pos)
  · exact hpos.mono (fun m hm => centeredRedrawCoupling_fst P.law _ (P.truncationSet_measurable m) hm)
  · exact hpos.mono (fun m hm => centeredRedrawCoupling_snd P.law _ (P.truncationSet_measurable m) hm)
  · exact hpos.mono (fun m hm => P.centeredTruncation_UV_memLp m hm)

end EllipticLaw
