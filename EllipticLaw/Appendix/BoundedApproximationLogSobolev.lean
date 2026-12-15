module

public import EllipticLaw.Appendix.CubeDensityRatio
public import EllipticLaw.Appendix.BoundedPairApproximation
public import EllipticLaw.Appendix.BoundedDiagonalApproximation

/-! # Appendix A.5: every constructed auxiliary law has a logarithmic Sobolev inequality -/

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.boundedApproximation_logSobolev (P : PairLaw) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ HasLogSobolev (P.boundedApproximation n).law C := by
  obtain ⟨D, hD⟩ := P.boundedApproximation_uniform_density
  exact cube_bounded_density_hasLogSobolev (P.boundedApproximation n).law
    (P.smoothingRadius_pos (n + P.approximationParameters.start))
    (P.approximationStage n).cube_support ⟨D, hD n⟩
    (P.boundedApproximation_positive_density n)

theorem DiagonalLaw.boundedApproximation_logSobolev (D : DiagonalLaw) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ HasLogSobolev (D.boundedApproximation n).law C := by
  obtain ⟨B, hB⟩ := D.boundedApproximation_uniform_density
  exact cube_bounded_density_hasLogSobolev (D.boundedApproximation n).law
    (D.smoothingRadius_pos (n + D.approximationParameters.start))
    (D.approximationStage n).cube_support ⟨B, hB n⟩
    (D.boundedApproximation_positive_density n)

end EllipticLaw
