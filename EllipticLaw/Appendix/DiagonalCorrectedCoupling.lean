module

public import EllipticLaw.Appendix.DiagonalCorrectedSupport
public import EllipticLaw.Appendix.DiagonalSmoothedCoupling

/-! # Appendix A.5: the covariance-preserving diagonal approximation has vanishing coupling error -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def DiagonalLaw.correctedTruncationCoupling (D : DiagonalLaw) (ell : ℝ) (m : ℕ) :
    Measure (Coordinates D.dim × Coordinates D.dim) :=
  replaceSecondCoupling (D.smoothedTruncationCoupling m) D.law (D.correctiveLaw ell m) (D.correctionWeight ell m)

theorem DiagonalLaw.correctedTruncationCoupling_fst_eventually (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∀ᶠ m in atTop, Measure.map Prod.fst (D.correctedTruncationCoupling ell m) = D.law := by
  filter_upwards [D.correctiveCovariance_eventual_bounds hell hgap,
    exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
      D.truncationSet_monotone D.truncationSet_cover] with m hb hm
  exact replaceSecondCoupling_fst _ _ _ _ (by exact_mod_cast hb.2.2.2.le) (D.smoothedTruncationCoupling_fst m hm)

theorem DiagonalLaw.correctedTruncationCoupling_snd_eventually (D : DiagonalLaw) (ell : ℝ) :
    ∀ᶠ m in atTop, Measure.map Prod.snd (D.correctedTruncationCoupling ell m) = D.correctedTruncationLaw ell m := by
  filter_upwards [exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover] with m hm
  exact replaceSecondCoupling_snd _ _ _ _ _ (D.smoothedTruncationCoupling_snd m hm)

theorem DiagonalLaw.correctedCoupling_linear_error_tendsto (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law)
    (L : Coordinates D.dim →L[ℝ] ℂ) (hL : (∫ x, L x ∂D.law) = 0) :
    Tendsto (fun m => ∫ ω : Coordinates D.dim × Coordinates D.dim, ‖L ω.1 - L ω.2‖ ^ 2
      ∂D.correctedTruncationCoupling ell m) atTop (nhds 0) := by
  have hpos := exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover
  apply replaceSecondCoupling_mean_square_tendsto D.law D.smoothedTruncationCoupling D.smoothedTruncationLaw
    (D.correctiveLaw ell) (D.correctionWeight ell) _ (D.correctionWeight_tendsto_zero hell) _ _
    (D.memLp_coordinates.continuousLinearMap_comp L) _
    (fun m => (covarianceCubeLaw_memLp _).continuousLinearMap_comp L)
    (D.smoothedCoupling_linear_error_tendsto L hL)
    (weighted_bounded_linear_moment_tendsto_zero (D.correctiveLaw ell) (D.correctionWeight ell)
      (D.correctionWeight_tendsto_zero hell) (by positivity) (D.correctiveLaw_uniform_support hell hgap) L)
  · exact (D.correctiveCovariance_eventual_bounds hell hgap).mono (fun _ hm => by exact_mod_cast hm.2.2.2.le)
  · exact hpos.mono (fun m hm => D.smoothedTruncationCoupling_fst m hm)
  · exact hpos.mono (fun m hm => D.smoothedTruncationCoupling_snd m hm)
  · exact hpos.mono (fun m hm => (D.smoothedTruncation_memLp m hm).continuousLinearMap_comp L)

theorem DiagonalLaw.correctedCoupling_label_error_tendsto (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    Tendsto (fun m => ∫ ω : Coordinates D.dim × Coordinates D.dim, ‖D.label ω.1 - D.label ω.2‖ ^ 2
      ∂D.correctedTruncationCoupling ell m) atTop (nhds 0) :=
  D.correctedCoupling_linear_error_tendsto hell hgap D.label.toContinuousLinearMap D.centered

end EllipticLaw
