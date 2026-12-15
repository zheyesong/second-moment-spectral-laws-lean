module

public import EllipticLaw.Appendix.CorrectedMoments
public import EllipticLaw.Appendix.SmoothedCoupling

/-! # Appendix A.5: the exactly covariance-preserving laws approximate the original pair in mean square -/

@[expose] public section

noncomputable section
open scoped MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.correctedTruncationCoupling (P : PairLaw) (ell : ℝ) (m : ℕ) :
    Measure (Coordinates P.dim × Coordinates P.dim) :=
  replaceSecondCoupling (P.smoothedTruncationCoupling m) P.law (P.correctiveLaw ell m) (P.correctionWeight ell m)

theorem PairLaw.correctedTruncationCoupling_fst_eventually (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∀ᶠ m in atTop, Measure.map Prod.fst (P.correctedTruncationCoupling ell m) = P.law := by
  filter_upwards [P.correctiveCovariance_eventual_bounds hell hgap,
    exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
      P.truncationSet_monotone P.truncationSet_cover] with m hb hm
  exact replaceSecondCoupling_fst _ _ _ _ (by exact_mod_cast hb.2.2.2.le) (P.smoothedTruncationCoupling_fst m hm)

theorem PairLaw.correctedTruncationCoupling_snd_eventually (P : PairLaw) (ell : ℝ) :
    ∀ᶠ m in atTop, Measure.map Prod.snd (P.correctedTruncationCoupling ell m) = P.correctedTruncationLaw ell m := by
  filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover] with m hm
  exact replaceSecondCoupling_snd _ _ _ _ _ (P.smoothedTruncationCoupling_snd m hm)

set_option maxHeartbeats 1000000 in
theorem PairLaw.correctedCoupling_linear_error_tendsto (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law)
    (L : Coordinates P.dim →L[ℝ] ℂ) (hL : (∫ x, L x ∂P.law) = 0) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖L ω.1 - L ω.2‖ ^ 2
      ∂P.correctedTruncationCoupling ell m) atTop (nhds 0) := by
  have hpos := exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover
  apply replaceSecondCoupling_mean_square_tendsto P.law P.smoothedTruncationCoupling P.smoothedTruncationLaw
    (P.correctiveLaw ell) (P.correctionWeight ell) _ (P.correctionWeight_tendsto_zero hell) _ _
    (P.memLp_coordinates.continuousLinearMap_comp L) _
    (fun m => (covarianceCubeLaw_memLp _).continuousLinearMap_comp L)
    (P.smoothedCoupling_linear_error_tendsto L hL)
    (weighted_bounded_linear_moment_tendsto_zero (P.correctiveLaw ell) (P.correctionWeight ell)
      (P.correctionWeight_tendsto_zero hell) (by positivity) (P.correctiveLaw_uniform_support hell hgap) L)
  · exact (P.correctiveCovariance_eventual_bounds hell hgap).mono (fun _ hm => by exact_mod_cast hm.2.2.2.le)
  · exact hpos.mono (fun m hm => P.smoothedTruncationCoupling_fst m hm)
  · exact hpos.mono (fun m hm => P.smoothedTruncationCoupling_snd m hm)
  · exact hpos.mono (fun m hm => (P.smoothedTruncation_memLp m hm).continuousLinearMap_comp L)

theorem PairLaw.correctedCoupling_U_error_tendsto (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.U ω.1 - P.U ω.2‖ ^ 2
      ∂P.correctedTruncationCoupling ell m) atTop (nhds 0) :=
  P.correctedCoupling_linear_error_tendsto hell hgap P.U.toContinuousLinearMap P.centered_U

theorem PairLaw.correctedCoupling_V_error_tendsto (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.V ω.1 - P.V ω.2‖ ^ 2
      ∂P.correctedTruncationCoupling ell m) atTop (nhds 0) :=
  P.correctedCoupling_linear_error_tendsto hell hgap P.V.toContinuousLinearMap P.centered_V

set_option maxHeartbeats 1000000 in
theorem PairLaw.correctedCoupling_UV_error_tendsto (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖P.U ω.1 * P.V ω.1 - P.U ω.2 * P.V ω.2‖ ^ 2
      ∂P.correctedTruncationCoupling ell m) atTop (nhds 0) := by
  have hpos := exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover
  apply replaceSecondCoupling_mean_square_tendsto P.law P.smoothedTruncationCoupling P.smoothedTruncationLaw
    (P.correctiveLaw ell) (P.correctionWeight ell) _ (P.correctionWeight_tendsto_zero hell) _ _ P.memLp_UV _
    (fun m => covarianceCubeLaw_product_memLp _ P.U.toContinuousLinearMap P.V.toContinuousLinearMap)
    P.smoothedCoupling_UV_error_tendsto
    (weighted_bounded_product_moment_tendsto_zero (P.correctiveLaw ell) (P.correctionWeight ell)
      (P.correctionWeight_tendsto_zero hell) (by positivity) (P.correctiveLaw_uniform_support hell hgap)
      P.U.toContinuousLinearMap P.V.toContinuousLinearMap)
  · exact (P.correctiveCovariance_eventual_bounds hell hgap).mono (fun _ hm => by exact_mod_cast hm.2.2.2.le)
  · exact hpos.mono (fun m hm => P.smoothedTruncationCoupling_fst m hm)
  · exact hpos.mono (fun m hm => P.smoothedTruncationCoupling_snd m hm)
  · exact hpos.mono (fun m hm => P.smoothedTruncation_UV_memLp m hm)

end EllipticLaw
