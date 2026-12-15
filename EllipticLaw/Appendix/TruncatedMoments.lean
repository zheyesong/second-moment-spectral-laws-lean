module

public import EllipticLaw.Appendix.PairTruncation

/-! # Appendix A.5: conditional means and covariance moments converge -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

theorem conditional_integral_exhaustion_tendsto {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω)
    (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E) (hcover : (⋃ n, E n) = Set.univ)
    {f : Ω → F} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, f x ∂cond μ (E n)) atTop (nhds (∫ x, f x ∂μ)) := by
  have hprob := exhaustion_probability_tendsto_one μ E hE hmono hcover
  have hinside := tendsto_setIntegral_of_monotone hE hmono (show IntegrableOn f (⋃ n, E n) μ from hf.restrict)
  rw [hcover, setIntegral_univ] at hinside
  have h := (hprob.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).smul hinside
  simp only [inv_one, one_smul] at h
  exact h.congr' (Filter.Eventually.of_forall (fun n => (integral_cond_smul μ (E n) f).symm))

theorem PairLaw.truncated_U_mean_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ x, P.U x ∂cond P.law (P.truncationSet m)) atTop (nhds 0) := by
  have h := conditional_integral_exhaustion_tendsto P.law P.truncationSet
    P.truncationSet_measurable P.truncationSet_monotone P.truncationSet_cover P.integrable_U
  rwa [P.centered_U] at h

theorem PairLaw.truncated_V_mean_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ x, P.V x ∂cond P.law (P.truncationSet m)) atTop (nhds 0) := by
  have h := conditional_integral_exhaustion_tendsto P.law P.truncationSet
    P.truncationSet_measurable P.truncationSet_monotone P.truncationSet_cover P.integrable_V
  rwa [P.centered_V] at h

theorem PairLaw.truncated_coordinate_mean_tendsto (P : PairLaw) (i : Fin P.dim) :
    Tendsto (fun m => ∫ x : Coordinates P.dim, x i ∂cond P.law (P.truncationSet m)) atTop (nhds 0) := by
  have h := conditional_integral_exhaustion_tendsto P.law P.truncationSet
    P.truncationSet_measurable P.truncationSet_monotone P.truncationSet_cover
    ((P.memLp_realCoordinate i).integrable (by norm_num))
  rwa [P.centered_realCoordinate i] at h

theorem PairLaw.truncated_coordinateProduct_tendsto (P : PairLaw) (i j : Fin P.dim) :
    Tendsto (fun m => ∫ x : Coordinates P.dim, x i * x j ∂cond P.law (P.truncationSet m))
      atTop (nhds (∫ x : Coordinates P.dim, x i * x j ∂P.law)) :=
  conditional_integral_exhaustion_tendsto P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover (P.integrable_realCoordinateProduct i j)

theorem PairLaw.truncated_U_square_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ x, ‖P.U x‖ ^ 2 ∂cond P.law (P.truncationSet m)) atTop (nhds 1) := by
  have h := conditional_integral_exhaustion_tendsto P.law P.truncationSet
    P.truncationSet_measurable P.truncationSet_monotone P.truncationSet_cover P.square_integrable_U
  rwa [P.variance_U] at h

theorem PairLaw.truncated_V_square_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ x, ‖P.V x‖ ^ 2 ∂cond P.law (P.truncationSet m)) atTop (nhds 1) := by
  have h := conditional_integral_exhaustion_tendsto P.law P.truncationSet
    P.truncationSet_measurable P.truncationSet_monotone P.truncationSet_cover P.square_integrable_V
  rwa [P.variance_V] at h

theorem PairLaw.truncated_UV_square_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ x, ‖P.U x * P.V x‖ ^ 2 ∂cond P.law (P.truncationSet m))
      atTop (nhds (∫ x, ‖P.U x * P.V x‖ ^ 2 ∂P.law)) :=
  conditional_integral_exhaustion_tendsto P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover P.mixed_integrable

theorem DiagonalLaw.truncated_mean_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => ∫ x, D.label x ∂cond D.law (D.truncationSet m)) atTop (nhds 0) := by
  have h := conditional_integral_exhaustion_tendsto D.law D.truncationSet
    D.truncationSet_measurable D.truncationSet_monotone D.truncationSet_cover D.integrable_label
  rwa [D.centered] at h

theorem DiagonalLaw.truncated_square_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => ∫ x, ‖D.label x‖ ^ 2 ∂cond D.law (D.truncationSet m)) atTop (nhds 1) := by
  have h := conditional_integral_exhaustion_tendsto D.law D.truncationSet
    D.truncationSet_measurable D.truncationSet_monotone D.truncationSet_cover D.square_integrable
  rwa [D.variance] at h

end EllipticLaw
