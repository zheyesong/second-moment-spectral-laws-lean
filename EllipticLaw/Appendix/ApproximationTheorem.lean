module

public import EllipticLaw.Appendix.BoundedApproximationLogSobolev
public import EllipticLaw.Appendix.ApproximationDistance

/-! # Lemma 3.7: all properties of the actual bounded reciprocal approximations -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

/-- The concrete laws and couplings are `boundedApproximation` and
`boundedApproximationCoupling`. Means are zero and marginal variances are one because
each approximant is an actual `PairLaw` or `DiagonalLaw` on the original support maps. -/
structure BoundedApproximationProperties (P : PairLaw) (D : DiagonalLaw) : Prop where
  pair_dimension : ∀ n, (P.boundedApproximation n).dim = P.dim
  diagonal_dimension : ∀ n, (D.boundedApproximation n).dim = D.dim
  pair_U : ∀ n, (P.boundedApproximation n).U = P.U
  pair_V : ∀ n, (P.boundedApproximation n).V = P.V
  diagonal_label : ∀ n, (D.boundedApproximation n).label = D.label
  pair_covariance : ∀ n, coordinateCovariance (P.boundedApproximation n).law = coordinateCovariance P.law
  diagonal_covariance : ∀ n, coordinateCovariance (D.boundedApproximation n).law = coordinateCovariance D.law
  tau_preserved : ∀ n, (P.boundedApproximation n).tau = P.tau
  kappa_preserved : ∀ n, (P.boundedApproximation n).kappa = P.kappa
  pair_support : ∀ n, ∃ B : ℝ, ∀ᵐ x ∂(P.boundedApproximation n).law, ‖x‖ ≤ B
  diagonal_support : ∀ n, ∃ B : ℝ, ∀ᵐ x ∂(D.boundedApproximation n).law, ‖x‖ ≤ B
  pair_density : ∃ C : ℝ≥0, ∀ n, (P.boundedApproximation n).law ≤ (C : ℝ≥0∞) • volume
  diagonal_density : ∃ C : ℝ≥0, ∀ n, (D.boundedApproximation n).law ≤ (C : ℝ≥0∞) • volume
  mixed_moment : ∃ C : ℝ, 0 < C ∧ ∀ n,
    (∫ x, ‖(P.boundedApproximation n).U x * (P.boundedApproximation n).V x‖ ^ 2
      ∂(P.boundedApproximation n).law) ≤ C
  pair_logSobolev : ∀ n, ∃ C : ℝ, 0 < C ∧ HasLogSobolev (P.boundedApproximation n).law C
  diagonal_logSobolev : ∀ n, ∃ C : ℝ, 0 < C ∧ HasLogSobolev (D.boundedApproximation n).law C
  pair_coupling_original : ∀ n, Measure.map Prod.fst (P.boundedApproximationCoupling n) = P.law
  pair_coupling_approximation : ∀ n,
    Measure.map Prod.snd (P.boundedApproximationCoupling n) = (P.boundedApproximation n).law
  diagonal_coupling_original : ∀ n, Measure.map Prod.fst (D.boundedApproximationCoupling n) = D.law
  diagonal_coupling_approximation : ∀ n,
    Measure.map Prod.snd (D.boundedApproximationCoupling n) = (D.boundedApproximation n).law
  U_meanSquare : Tendsto (fun n => ∫ ω, ‖P.U ω.1 - P.U ω.2‖ ^ 2 ∂P.boundedApproximationCoupling n)
    atTop (nhds 0)
  V_meanSquare : Tendsto (fun n => ∫ ω, ‖P.V ω.1 - P.V ω.2‖ ^ 2 ∂P.boundedApproximationCoupling n)
    atTop (nhds 0)
  UV_meanSquare : Tendsto (fun n => ∫ ω, ‖P.U ω.1 * P.V ω.1 - P.U ω.2 * P.V ω.2‖ ^ 2
    ∂P.boundedApproximationCoupling n) atTop (nhds 0)
  diagonal_meanSquare : Tendsto (fun n => ∫ ω, ‖D.label ω.1 - D.label ω.2‖ ^ 2
    ∂D.boundedApproximationCoupling n) atTop (nhds 0)
  gamma_limit : Tendsto (fun n => (P.boundedApproximation n).gamma) atTop (nhds P.gamma)
  distances_limit : Tendsto (fun n => P.approximationDistance n + D.approximationDistance n) atTop (nhds 0)

theorem boundedApproximation_theorem (P : PairLaw) (D : DiagonalLaw) : BoundedApproximationProperties P D where
  pair_dimension := P.boundedApproximation_dim
  diagonal_dimension := D.boundedApproximation_dim
  pair_U := P.boundedApproximation_U
  pair_V := P.boundedApproximation_V
  diagonal_label := D.boundedApproximation_label
  pair_covariance := P.boundedApproximation_covariance
  diagonal_covariance := D.boundedApproximation_covariance
  tau_preserved := P.boundedApproximation_tau
  kappa_preserved := P.boundedApproximation_kappa
  pair_support := P.boundedApproximation_bounded_support
  diagonal_support := D.boundedApproximation_bounded_support
  pair_density := P.boundedApproximation_uniform_density
  diagonal_density := D.boundedApproximation_uniform_density
  mixed_moment := P.boundedApproximation_uniform_mixed_moment
  pair_logSobolev := P.boundedApproximation_logSobolev
  diagonal_logSobolev := D.boundedApproximation_logSobolev
  pair_coupling_original := P.boundedApproximationCoupling_fst
  pair_coupling_approximation := P.boundedApproximationCoupling_snd
  diagonal_coupling_original := D.boundedApproximationCoupling_fst
  diagonal_coupling_approximation := D.boundedApproximationCoupling_snd
  U_meanSquare := P.boundedApproximation_U_error_tendsto
  V_meanSquare := P.boundedApproximation_V_error_tendsto
  UV_meanSquare := P.boundedApproximation_UV_error_tendsto
  diagonal_meanSquare := D.boundedApproximation_label_error_tendsto
  gamma_limit := P.boundedApproximation_gamma_tendsto
  distances_limit := approximationDistance_sum_tendsto P D

end EllipticLaw
