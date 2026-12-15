module

public import EllipticLaw.Appendix.CoupledStarMeanSquare
public import EllipticLaw.Appendix.ActualStarRepresentation

/-! # Appendix A.4: mean-square control of the actual determinant under one owned-star replacement -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem characteristicDeterminant_ownedStar_meanSquare_bound (P : PairLaw) (D : DiagonalLaw)
    {n : ℕ} (S : Profile (Fin n)) (a : Fin n) (z : ℂ) (ω0 : SampleSpace P D n)
    (C : StarSupportCoupling P D) :
    ∃ c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ,
      (∀ ω : StarCoordinates P D (Fin n),
        characteristicDeterminant (reciprocalMatrix P D S (replaceOwnedStarSample P D a ω0 ω)) z =
          starPolynomialEval P D c ω) ∧
      (∫ x, ‖characteristicDeterminant (reciprocalMatrix P D S
        (replaceOwnedStarSample P D a ω0 (coupledStarLeft x))) z -
        characteristicDeterminant (reciprocalMatrix P D S
          (replaceOwnedStarSample P D a ω0 (coupledStarRight x))) z‖ ^ 2
            ∂coupledStarMeasure C (Fin n)) ≤
        starTransportSquareConstant P D * (C.pairDistance + C.diagonalDistance) ^ 2 * starPaperBSq P D c := by
  obtain ⟨c, hc⟩ := characteristicDeterminant_ownedStar_representation P D S a z ω0
  refine ⟨c, hc, ?_⟩
  simpa only [hc] using coupledStar_error_distance_bound C c

end EllipticLaw
