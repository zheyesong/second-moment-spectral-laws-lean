module

public import EllipticLaw.Appendix.CoupledStarFeatures

/-! # Appendix A.4: orthogonality survives a coupling of entire independent blocks -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem coupledStar_difference_secondMoment (C : StarSupportCoupling P D)
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    (∫ x, ‖starPolynomialEval P D c (coupledStarLeft x) -
      starPolynomialEval P D c (coupledStarRight x)‖ ^ 2 ∂coupledStarMeasure C ι) =
      ∑ g, ∫ x, ‖starComponent P D c g (coupledStarLeft x) -
        starComponent P D c g (coupledStarRight x)‖ ^ 2 ∂coupledStarMeasure C ι := by
  have h := groupedSupportFeatures_second_moment C.blockMeasure (signedStarCoefficient c)
    coupledStarFeatureFactor (fun a => starFeatureComponent a.1) starComponentSupport
    (coupledStarFeatureFactor_memLp C) coupledStarFeatureFactor_outside
    (coupledStarFeatureFactor_centered C) starComponentSupport_injective
  simpa only [signedStarFeatureSum, signedStarComponentSum, coupledStarMeasure] using! h

end EllipticLaw
