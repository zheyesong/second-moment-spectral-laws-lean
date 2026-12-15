module

public import EllipticLaw.Section3TwoInputs
public import EllipticLaw.Appendix.PressureLowerFromPermanent

/-! # Section 3 with only the Hermitized regularized upper limit open

The full-star small balls, finite permanent capacity bound, Gaussian pressure
lower bound, concentration, approximation transport, and potential-to-measure
steps are proved. The remaining hypothesis is explicitly the expected
regularized-potential upper limit for each bounded approximation.
-/

@[expose] public section
noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def Section3RegularizedInput (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) : Prop :=
  ∀ (m : ℕ) (z : ℂ), z ∉ focalSegment P.rho →
    RegularizedPotentialUpper (P.boundedApproximation m) (D.boundedApproximation m)
      S z (horizontalEllipticPotential P.rho z)

theorem section3RemainingInputs_of_regularizedUpper (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hReg : Section3RegularizedInput P D S) :
    Section3RemainingInputs P D S :=
  ⟨gaussianPressureLower_proved S (norm_nonneg P.tau) P.tau_lt_one, hReg⟩

theorem pointwiseExpectedPotential_of_regularizedUpper (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hReg : Section3RegularizedInput P D S) :
    Obligations.PointwiseExpectedPotential P D S :=
  pointwiseExpectedPotential_of_pressure_regularizedUpper P D S
    (section3RemainingInputs_of_regularizedUpper P D S hReg)

theorem almostSureEllipticLaw_of_regularizedUpper (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau = (P.rho:ℂ)) (hReg : Section3RegularizedInput P D S) :
    Obligations.AlmostSureEllipticLaw P D S :=
  almostSureEllipticLaw_of_pressure_regularizedUpper P D S hτ
    (section3RemainingInputs_of_regularizedUpper P D S hReg)

theorem almostSureEllipticLaw_of_rotated_regularizedUpper (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence)
    (hReg : Section3RegularizedInput
      (P.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau))
      (D.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau)) S) :
    Obligations.AlmostSureEllipticLaw P D S :=
  almostSureEllipticLaw_of_rotated_pressure_regularizedUpper P D S
    (section3RemainingInputs_of_regularizedUpper _ _ S hReg)

end EllipticLaw
