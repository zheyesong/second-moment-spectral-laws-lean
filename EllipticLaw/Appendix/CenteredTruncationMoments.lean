module

public import EllipticLaw.Appendix.CenteredObservableLaws
public import EllipticLaw.Appendix.CenteredConditionalMoments
public import EllipticLaw.Appendix.TruncationSupport

/-! # Appendix A.5: actual centered truncations retain all three pair moments in the limit -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.centeredTruncation_U_square_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ x, ‖P.U x‖ ^ 2 ∂P.centeredTruncationLaw m) atTop (nhds 1) := by
  have h := centered_conditional_second_moment_tendsto P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover P.memLp_U P.centered_U
  rw [P.variance_U] at h
  apply h.congr'
  filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover] with m hm
  exact (centeredCoordinateLaw_linear_square_integral (cond P.law (P.truncationSet m))
    ((memLp_cond_of_memLp P.law (P.truncationSet m) hm P.memLp_coordinates).integrable (by norm_num))
    P.U.toContinuousLinearMap).symm

theorem PairLaw.centeredTruncation_V_square_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ x, ‖P.V x‖ ^ 2 ∂P.centeredTruncationLaw m) atTop (nhds 1) := by
  have h := centered_conditional_second_moment_tendsto P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover P.memLp_V P.centered_V
  rw [P.variance_V] at h
  apply h.congr'
  filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover] with m hm
  exact (centeredCoordinateLaw_linear_square_integral (cond P.law (P.truncationSet m))
    ((memLp_cond_of_memLp P.law (P.truncationSet m) hm P.memLp_coordinates).integrable (by norm_num))
    P.V.toContinuousLinearMap).symm

set_option maxHeartbeats 1000000 in
theorem PairLaw.centeredTruncation_UV_square_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ x, ‖P.U x * P.V x‖ ^ 2 ∂P.centeredTruncationLaw m) atTop
      (nhds (∫ x, ‖P.U x * P.V x‖ ^ 2 ∂P.law)) := by
  have h := centered_conditional_product_second_moment_tendsto P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover P.memLp_U P.memLp_V P.memLp_UV P.centered_U P.centered_V
  apply h.congr'
  filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover] with m hm
  exact (centeredCoordinateLaw_product_square_integral (cond P.law (P.truncationSet m))
    ((memLp_cond_of_memLp P.law (P.truncationSet m) hm P.memLp_coordinates).integrable (by norm_num))
    P.U.toContinuousLinearMap P.V.toContinuousLinearMap).symm

theorem PairLaw.centeredTruncation_memLp (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    MemLp (fun x : Coordinates P.dim => x) 2 (P.centeredTruncationLaw m) := by
  have := cond_isProbabilityMeasure (μ := P.law) hm
  exact centeredCoordinateLaw_memLp _ (memLp_cond_of_memLp P.law (P.truncationSet m) hm P.memLp_coordinates)

theorem PairLaw.centeredTruncation_centered (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    (∫ x : Coordinates P.dim, x ∂P.centeredTruncationLaw m) = 0 := by
  have := cond_isProbabilityMeasure (μ := P.law) hm
  exact centeredCoordinateLaw_centered _ (memLp_cond_of_memLp P.law (P.truncationSet m) hm P.memLp_coordinates)

theorem PairLaw.centeredTruncation_UV_memLp (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    MemLp (fun x => P.U x * P.V x) 2 (P.centeredTruncationLaw m) := by
  have := cond_isProbabilityMeasure (μ := P.law) hm
  exact centeredCoordinateLaw_product_memLp _ (memLp_cond_of_memLp P.law (P.truncationSet m) hm P.memLp_coordinates)
    P.U.toContinuousLinearMap P.V.toContinuousLinearMap (memLp_cond_of_memLp P.law (P.truncationSet m) hm P.memLp_UV)

theorem PairLaw.centeredTruncation_uniform_moment_bound (P : PairLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop,
      (∫ x, ‖P.U x‖ ^ 2 ∂P.centeredTruncationLaw m) ≤ C ∧
      (∫ x, ‖P.V x‖ ^ 2 ∂P.centeredTruncationLaw m) ≤ C ∧
      (∫ x, ‖P.U x * P.V x‖ ^ 2 ∂P.centeredTruncationLaw m) ≤ C := by
  let A := ∫ x, ‖P.U x * P.V x‖ ^ 2 ∂P.law
  have hA : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨A + 3, by linarith, ?_⟩
  filter_upwards [(tendsto_order.mp P.centeredTruncation_U_square_tendsto).2 2 (by norm_num),
    (tendsto_order.mp P.centeredTruncation_V_square_tendsto).2 2 (by norm_num),
    (tendsto_order.mp P.centeredTruncation_UV_square_tendsto).2 (A + 1) (by dsimp [A]; linarith)] with m hU hV hUV
  exact ⟨by linarith, by linarith, by linarith⟩

theorem DiagonalLaw.centeredTruncation_square_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => ∫ x, ‖D.label x‖ ^ 2 ∂D.centeredTruncationLaw m) atTop (nhds 1) := by
  have h := centered_conditional_second_moment_tendsto D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover D.memLp_label D.centered
  rw [D.variance] at h
  apply h.congr'
  filter_upwards [exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover] with m hm
  exact (centeredCoordinateLaw_linear_square_integral (cond D.law (D.truncationSet m))
    ((memLp_cond_of_memLp D.law (D.truncationSet m) hm D.memLp_coordinates).integrable (by norm_num))
    D.label.toContinuousLinearMap).symm

end EllipticLaw
