module

public import EllipticLaw.Appendix.CorrectedSupport
public import EllipticLaw.Appendix.BoundedCoordinateMoments

/-! # Appendix A.5: all three pair second moments converge after exact covariance repair -/

@[expose] public section

noncomputable section
open scoped MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.correctedTruncation_linear_square_tendsto (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law)
    (L : Coordinates P.dim →L[ℝ] ℂ) {A : ℝ}
    (hA : Tendsto (fun m => ∫ x, ‖L x‖ ^ 2 ∂P.smoothedTruncationLaw m) atTop (nhds A)) :
    Tendsto (fun m => ∫ x, ‖L x‖ ^ 2 ∂P.correctedTruncationLaw ell m) atTop (nhds A) := by
  apply lawMixture_integral_tendsto P.smoothedTruncationLaw (P.correctiveLaw ell) (P.correctionWeight ell)
  · exact (P.correctiveCovariance_eventual_bounds hell hgap).mono (fun _ hm => by exact_mod_cast hm.2.2.2.le)
  · filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
      P.truncationSet_monotone P.truncationSet_cover] with m hm
    exact memLp_norm_square_integrable ((P.smoothedTruncation_memLp m hm).continuousLinearMap_comp L)
  · exact Filter.Eventually.of_forall (fun m => memLp_norm_square_integrable ((covarianceCubeLaw_memLp _).continuousLinearMap_comp L))
  · exact hA
  · exact P.correctionWeight_tendsto_zero hell
  · exact weighted_bounded_linear_moment_tendsto_zero (P.correctiveLaw ell) (P.correctionWeight ell)
      (P.correctionWeight_tendsto_zero hell) (by positivity) (P.correctiveLaw_uniform_support hell hgap) L

theorem PairLaw.correctedTruncation_U_square_tendsto (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    Tendsto (fun m => ∫ x, ‖P.U x‖ ^ 2 ∂P.correctedTruncationLaw ell m) atTop (nhds 1) :=
  P.correctedTruncation_linear_square_tendsto hell hgap P.U.toContinuousLinearMap P.smoothedTruncation_U_square_tendsto

theorem PairLaw.correctedTruncation_V_square_tendsto (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    Tendsto (fun m => ∫ x, ‖P.V x‖ ^ 2 ∂P.correctedTruncationLaw ell m) atTop (nhds 1) :=
  P.correctedTruncation_linear_square_tendsto hell hgap P.V.toContinuousLinearMap P.smoothedTruncation_V_square_tendsto

theorem PairLaw.correctedTruncation_UV_square_tendsto (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    Tendsto (fun m => ∫ x, ‖P.U x * P.V x‖ ^ 2 ∂P.correctedTruncationLaw ell m) atTop
      (nhds (∫ x, ‖P.U x * P.V x‖ ^ 2 ∂P.law)) := by
  apply lawMixture_integral_tendsto P.smoothedTruncationLaw (P.correctiveLaw ell) (P.correctionWeight ell)
  · exact (P.correctiveCovariance_eventual_bounds hell hgap).mono (fun _ hm => by exact_mod_cast hm.2.2.2.le)
  · filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
      P.truncationSet_monotone P.truncationSet_cover] with m hm
    exact memLp_norm_square_integrable (P.smoothedTruncation_UV_memLp m hm)
  · exact Filter.Eventually.of_forall (fun m => memLp_norm_square_integrable
      (covarianceCubeLaw_product_memLp _ P.U.toContinuousLinearMap P.V.toContinuousLinearMap))
  · exact P.smoothedTruncation_UV_square_tendsto
  · exact P.correctionWeight_tendsto_zero hell
  · exact weighted_bounded_product_moment_tendsto_zero (P.correctiveLaw ell) (P.correctionWeight ell)
      (P.correctionWeight_tendsto_zero hell) (by positivity) (P.correctiveLaw_uniform_support hell hgap)
      P.U.toContinuousLinearMap P.V.toContinuousLinearMap

theorem PairLaw.correctedTruncation_UV_memLp (P : PairLaw) (ell : ℝ) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    MemLp (fun x => P.U x * P.V x) 2 (P.correctedTruncationLaw ell m) :=
  memLp_lawMixture _ _ _ (P.smoothedTruncation_UV_memLp m hm)
    (covarianceCubeLaw_product_memLp _ P.U.toContinuousLinearMap P.V.toContinuousLinearMap)

end EllipticLaw
