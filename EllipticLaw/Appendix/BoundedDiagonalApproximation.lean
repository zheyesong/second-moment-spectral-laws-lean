module

public import EllipticLaw.Appendix.DiagonalApproximationParameters

/-! # Appendix A.5: bounded diagonal laws with exact original covariance and vanishing coupling error -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def DiagonalLaw.boundedApproximation (D : DiagonalLaw) (n : ℕ) : DiagonalLaw :=
  D.withCovarianceLaw
    (D.correctedTruncationLaw D.approximationParameters.ell (n + D.approximationParameters.start))
    (D.approximationStage n).probability
    ⟨D.approximationParameters.densityBound, (D.approximationStage n).upper_density⟩
    (D.correctedTruncation_memLp _ _ (D.approximationStage n).truncation_positive)
    (D.correctedTruncation_centered _ _ (D.approximationStage n).truncation_positive)
    (D.approximationStage n).covariance

theorem DiagonalLaw.boundedApproximation_dim (D : DiagonalLaw) (n : ℕ) :
    (D.boundedApproximation n).dim = D.dim := rfl

theorem DiagonalLaw.boundedApproximation_law (D : DiagonalLaw) (n : ℕ) :
    (D.boundedApproximation n).law =
      D.correctedTruncationLaw D.approximationParameters.ell (n + D.approximationParameters.start) := rfl

theorem DiagonalLaw.boundedApproximation_covariance (D : DiagonalLaw) (n : ℕ) :
    coordinateCovariance (D.boundedApproximation n).law = coordinateCovariance D.law :=
  (D.approximationStage n).covariance

theorem DiagonalLaw.boundedApproximation_uniform_density (D : DiagonalLaw) :
    ∃ C : ℝ≥0, ∀ n, (D.boundedApproximation n).law ≤ (C : ℝ≥0∞) • volume :=
  ⟨D.approximationParameters.densityBound, fun n => (D.approximationStage n).upper_density⟩

theorem DiagonalLaw.boundedApproximation_bounded_support (D : DiagonalLaw) (n : ℕ) :
    ∃ B : ℝ, ∀ᵐ x ∂(D.boundedApproximation n).law, ‖x‖ ≤ B := by
  refine ⟨((D.dim : ℝ) + 1) * (D.smoothingRadius (n + D.approximationParameters.start) : ℝ), ?_⟩
  exact (D.approximationStage n).cube_support.mono
    (fun _ hx => coordinateCube_norm_le (D.smoothingRadius_pos _).le hx)

theorem DiagonalLaw.boundedApproximation_positive_density (D : DiagonalLaw) (n : ℕ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      c • volume.restrict (coordinateCube D.dim (D.smoothingRadius (n + D.approximationParameters.start))) ≤
        (D.boundedApproximation n).law := (D.approximationStage n).lower_density

def DiagonalLaw.boundedApproximationCoupling (D : DiagonalLaw) (n : ℕ) : Measure (Coordinates D.dim × Coordinates D.dim) :=
  D.correctedTruncationCoupling D.approximationParameters.ell (n + D.approximationParameters.start)

theorem DiagonalLaw.boundedApproximationCoupling_fst (D : DiagonalLaw) (n : ℕ) :
    Measure.map Prod.fst (D.boundedApproximationCoupling n) = D.law :=
  (D.approximationStage n).original_marginal

theorem DiagonalLaw.boundedApproximationCoupling_snd (D : DiagonalLaw) (n : ℕ) :
    Measure.map Prod.snd (D.boundedApproximationCoupling n) = (D.boundedApproximation n).law :=
  (D.approximationStage n).approximate_marginal

theorem DiagonalLaw.boundedApproximation_label (D : DiagonalLaw) (n : ℕ) :
    (D.boundedApproximation n).label = D.label := rfl

theorem DiagonalLaw.boundedApproximation_label_error_tendsto (D : DiagonalLaw) :
    Tendsto (fun n => ∫ ω : Coordinates D.dim × Coordinates D.dim, ‖D.label ω.1 - D.label ω.2‖ ^ 2
      ∂D.boundedApproximationCoupling n) atTop (nhds 0) :=
  (D.correctedCoupling_label_error_tendsto D.approximationParameters.ell_pos D.approximationParameters.gap).comp
    (tendsto_add_atTop_nat D.approximationParameters.start)

theorem DiagonalLaw.boundedApproximation_complex_second_moment (D : DiagonalLaw) (n : ℕ) :
    (∫ x, (D.boundedApproximation n).label x * (D.boundedApproximation n).label x
      ∂(D.boundedApproximation n).law) = ∫ x, D.label x * D.label x ∂D.law :=
  complex_linear_pair_moment_of_covariance _ D.law
    (D.correctedTruncation_memLp _ _ (D.approximationStage n).truncation_positive) D.memLp_coordinates
    (D.approximationStage n).covariance D.label D.label

end EllipticLaw
