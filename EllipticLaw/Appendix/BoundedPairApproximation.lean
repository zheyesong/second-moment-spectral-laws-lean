module

public import EllipticLaw.Appendix.PairApproximationParameters

/-!
# Appendix A.5: bounded pair laws with exact original covariance and moments

The logarithmic Sobolev transfer is separate. The laws constructed here are
actual `PairLaw` values satisfying all the original model assumptions.
-/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.boundedApproximation (P : PairLaw) (n : ℕ) : PairLaw :=
  P.withCovarianceLaw
    (P.correctedTruncationLaw P.approximationParameters.ell (n + P.approximationParameters.start))
    (P.approximationStage n).probability
    ⟨P.approximationParameters.densityBound, (P.approximationStage n).upper_density⟩
    (P.correctedTruncation_memLp _ _ (P.approximationStage n).truncation_positive)
    (P.correctedTruncation_centered _ _ (P.approximationStage n).truncation_positive)
    (P.correctedTruncation_UV_memLp _ _ (P.approximationStage n).truncation_positive)
    (P.approximationStage n).covariance

theorem PairLaw.boundedApproximation_dim (P : PairLaw) (n : ℕ) :
    (P.boundedApproximation n).dim = P.dim := rfl

theorem PairLaw.boundedApproximation_law (P : PairLaw) (n : ℕ) :
    (P.boundedApproximation n).law =
      P.correctedTruncationLaw P.approximationParameters.ell (n + P.approximationParameters.start) := rfl

theorem PairLaw.boundedApproximation_U (P : PairLaw) (n : ℕ) : (P.boundedApproximation n).U = P.U := rfl

theorem PairLaw.boundedApproximation_V (P : PairLaw) (n : ℕ) : (P.boundedApproximation n).V = P.V := rfl

theorem PairLaw.boundedApproximation_covariance (P : PairLaw) (n : ℕ) :
    coordinateCovariance (P.boundedApproximation n).law = coordinateCovariance P.law :=
  (P.approximationStage n).covariance

theorem PairLaw.boundedApproximation_tau (P : PairLaw) (n : ℕ) : (P.boundedApproximation n).tau = P.tau := by
  exact complex_linear_pair_moment_of_covariance _ P.law
    (P.correctedTruncation_memLp _ _ (P.approximationStage n).truncation_positive) P.memLp_coordinates
    (P.approximationStage n).covariance P.U P.V

theorem PairLaw.boundedApproximation_kappa (P : PairLaw) (n : ℕ) : (P.boundedApproximation n).kappa = P.kappa := by
  exact complex_linear_conjugate_moment_of_covariance _ P.law
    (P.correctedTruncation_memLp _ _ (P.approximationStage n).truncation_positive) P.memLp_coordinates
    (P.approximationStage n).covariance P.U P.V

theorem PairLaw.boundedApproximation_uniform_density (P : PairLaw) :
    ∃ C : ℝ≥0, ∀ n, (P.boundedApproximation n).law ≤ (C : ℝ≥0∞) • volume :=
  ⟨P.approximationParameters.densityBound, fun n => (P.approximationStage n).upper_density⟩

theorem PairLaw.boundedApproximation_bounded_support (P : PairLaw) (n : ℕ) :
    ∃ B : ℝ, ∀ᵐ x ∂(P.boundedApproximation n).law, ‖x‖ ≤ B := by
  refine ⟨((P.dim : ℝ) + 1) * (P.smoothingRadius (n + P.approximationParameters.start) : ℝ), ?_⟩
  exact (P.approximationStage n).cube_support.mono
    (fun _ hx => coordinateCube_norm_le (P.smoothingRadius_pos _).le hx)

theorem PairLaw.boundedApproximation_positive_density (P : PairLaw) (n : ℕ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      c • volume.restrict (coordinateCube P.dim (P.smoothingRadius (n + P.approximationParameters.start))) ≤
        (P.boundedApproximation n).law := (P.approximationStage n).lower_density

def PairLaw.boundedApproximationCoupling (P : PairLaw) (n : ℕ) : Measure (Coordinates P.dim × Coordinates P.dim) :=
  P.correctedTruncationCoupling P.approximationParameters.ell (n + P.approximationParameters.start)

theorem PairLaw.boundedApproximationCoupling_fst (P : PairLaw) (n : ℕ) :
    Measure.map Prod.fst (P.boundedApproximationCoupling n) = P.law :=
  (P.approximationStage n).original_marginal

theorem PairLaw.boundedApproximationCoupling_snd (P : PairLaw) (n : ℕ) :
    Measure.map Prod.snd (P.boundedApproximationCoupling n) = (P.boundedApproximation n).law :=
  (P.approximationStage n).approximate_marginal

theorem PairLaw.boundedApproximation_U_error_tendsto (P : PairLaw) :
    Tendsto (fun n => ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.U ω.1 - P.U ω.2‖ ^ 2
      ∂P.boundedApproximationCoupling n) atTop (nhds 0) :=
  (P.correctedCoupling_U_error_tendsto P.approximationParameters.ell_pos P.approximationParameters.gap).comp
    (tendsto_add_atTop_nat P.approximationParameters.start)

theorem PairLaw.boundedApproximation_V_error_tendsto (P : PairLaw) :
    Tendsto (fun n => ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.V ω.1 - P.V ω.2‖ ^ 2
      ∂P.boundedApproximationCoupling n) atTop (nhds 0) :=
  (P.correctedCoupling_V_error_tendsto P.approximationParameters.ell_pos P.approximationParameters.gap).comp
    (tendsto_add_atTop_nat P.approximationParameters.start)

theorem PairLaw.boundedApproximation_UV_error_tendsto (P : PairLaw) :
    Tendsto (fun n => ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.U ω.1 * P.V ω.1 - P.U ω.2 * P.V ω.2‖ ^ 2
      ∂P.boundedApproximationCoupling n) atTop (nhds 0) :=
  (P.correctedCoupling_UV_error_tendsto P.approximationParameters.ell_pos P.approximationParameters.gap).comp
    (tendsto_add_atTop_nat P.approximationParameters.start)

theorem PairLaw.boundedApproximation_mixed_second_moment_tendsto (P : PairLaw) :
    Tendsto (fun n => ∫ x, ‖(P.boundedApproximation n).U x * (P.boundedApproximation n).V x‖ ^ 2
      ∂(P.boundedApproximation n).law) atTop (nhds (∫ x, ‖P.U x * P.V x‖ ^ 2 ∂P.law)) :=
  (P.correctedTruncation_UV_square_tendsto P.approximationParameters.ell_pos P.approximationParameters.gap).comp
    (tendsto_add_atTop_nat P.approximationParameters.start)

theorem PairLaw.boundedApproximation_gamma_tendsto (P : PairLaw) :
    Tendsto (fun n => (P.boundedApproximation n).gamma) atTop (nhds P.gamma) := by
  have h := P.boundedApproximation_mixed_second_moment_tendsto.sub
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖P.tau‖ ^ 2) atTop (nhds (‖P.tau‖ ^ 2)))
  rw [← P.gamma_eq] at h
  apply h.congr'
  exact Filter.Eventually.of_forall (fun n => by
    dsimp only
    rw [(P.boundedApproximation n).gamma_eq, P.boundedApproximation_tau n])

end EllipticLaw
