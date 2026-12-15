module

public import EllipticLaw.Appendix.RadiusCubeLogSobolev

/-! # Appendix A.5: the uniform finite-dimensional cube logarithmic Sobolev inequality -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem unitCube_logSobolev (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (g : Fin n → (Fin n → ℝ) → ℝ) (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hD : HasCoordinateDerivatives f g) :
    functionalEntropy (unitCubeProbability n) (fun x => f (unitCubeReal x) ^ 2) ≤
      16 * ∫ x, coordinateDerivativeEnergy g (unitCubeReal x) ∂unitCubeProbability n := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hh := radiusCube_logSobolev 1 n f g hf hg hD
  simpa only [radiusCubeProbability, unitCubeProbability, radiusIntervalProbability,
    unitIntervalProbability, uniformInterval, uniformBoundedInterval, radiusCubeReal, unitCubeReal,
    one_pow, mul_one] using! hh

end EllipticLaw
