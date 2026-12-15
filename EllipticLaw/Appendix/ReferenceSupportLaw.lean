module

public import EllipticLaw.Appendix.SupportLawStarSmallBall
public import EllipticLaw.Appendix.CoupledStarMeanSquare

/-! # Restore fixed support labels after choosing a new source law

The support geometry and the star coefficient scale do not depend on which
admissible law is chosen as the source of a coupling.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def StarSupportLaw.restoreReference {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D)
    (hP : ∃ C : ℝ≥0, L.pairMeasure ≤ (C:ℝ≥0∞) • volume)
    (hD : ∃ C : ℝ≥0, L.diagonalMeasure ≤ (C:ℝ≥0∞) • volume)
    (hK : ‖∫ x, P.U x*conj (P.V x) ∂L.pairMeasure‖ < 1)
    (T : StarSupportLaw (L.toPairLaw hP hK) (L.toDiagonalLaw hD)) : StarSupportLaw P D where
  pairMeasure := T.pairMeasure
  diagonalMeasure := T.diagonalMeasure
  pairProbability := T.pairProbability
  diagonalProbability := T.diagonalProbability
  pairCoordinates_memLp := T.pairCoordinates_memLp
  diagonalCoordinates_memLp := T.diagonalCoordinates_memLp
  pairCoordinates_centered := T.pairCoordinates_centered
  diagonalCoordinates_centered := T.diagonalCoordinates_centered
  centeredProduct_memLp := by
    simpa only [StarSupportLaw.toPairLaw_tau] using! T.centeredProduct_memLp
  centeredProduct_centered := by
    simpa only [StarSupportLaw.toPairLaw_tau] using! T.centeredProduct_centered
  variance_U := T.variance_U
  variance_V := T.variance_V
  diagonal_variance := T.diagonal_variance

theorem StarSupportLaw.restoreReference_envelope {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D)
    (hP : ∃ C : ℝ≥0, L.pairMeasure ≤ (C:ℝ≥0∞) • volume)
    (hD : ∃ C : ℝ≥0, L.diagonalMeasure ≤ (C:ℝ≥0∞) • volume)
    (hK : ‖∫ x, P.U x*conj (P.V x) ∂L.pairMeasure‖ < 1)
    (T : StarSupportLaw (L.toPairLaw hP hK) (L.toDiagonalLaw hD)) {B : ℝ≥0} {M : ℝ}
    (hT : HasStarLawEnvelope T B M) : HasStarLawEnvelope (L.restoreReference hP hD hK T) B M := hT

theorem starTransportSquareConstant_toSupportLaws {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D)
    (hP : ∃ C : ℝ≥0, L.pairMeasure ≤ (C:ℝ≥0∞) • volume)
    (hD : ∃ C : ℝ≥0, L.diagonalMeasure ≤ (C:ℝ≥0∞) • volume)
    (hK : ‖∫ x, P.U x*conj (P.V x) ∂L.pairMeasure‖ < 1) :
    starTransportSquareConstant (L.toPairLaw hP hK) (L.toDiagonalLaw hD)=starTransportSquareConstant P D := rfl

end EllipticLaw
