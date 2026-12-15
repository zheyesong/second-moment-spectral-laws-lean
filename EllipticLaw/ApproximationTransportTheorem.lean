module

public import EllipticLaw.Appendix.BoundedMatrixTransport
public import EllipticLaw.Appendix.StarSmallBallTheorem

/-! # Proposition 3.6 for the constructed bounded approximations without small-ball hypotheses -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem boundedApproximation_expected_error_transport_unconditional (P : PairLaw) (D : DiagonalLaw) :
    ∃ A : ℝ, 0 ≤ A ∧ Tendsto (boundedMatrixTransportRate P D A) atTop (nhds 0) ∧
    ∀ᶠ m in atTop, ∀ (n : ℕ), 0 < n → ∀ (S : Profile (Fin n)),
      (∀ i j, S i j = S j i) → ∀ (z : ℂ), z ≠ 0 → ∀ u : ℝ,
      (∫ ω, |normalizedLogDet (reciprocalMatrix P D S ω) z - u| ∂sampleMeasure P D n) ≤
        boundedMatrixTransportRate P D A m +
        ∫ ω, |normalizedLogDet (reciprocalMatrix (P.boundedApproximation m)
          (D.boundedApproximation m) S ω) z - u|
            ∂sampleMeasure (P.boundedApproximation m) (D.boundedApproximation m) n := by
  obtain ⟨A,hA,hSf,hSg⟩ := original_and_bounded_star_smallBall P D
  exact ⟨A,hA,boundedMatrixTransportRate_tendsto P D A,
    boundedApproximation_expected_error_transport P D A hA hSf hSg⟩

end EllipticLaw
