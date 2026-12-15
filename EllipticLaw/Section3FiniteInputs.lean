module

public import EllipticLaw.Section3TwoInputs
public import EllipticLaw.Appendix.PressureLowerFromPermanent

/-! # Section 3 with only the finite permanent inequality and Hermitized upper input open -/

@[expose] public section
noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem section3RemainingInputs_of_permanent_regularizedUpper (hPerm : SupportedPermanentLower)
    (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (hReg : ∀ (m : ℕ) (z : ℂ), z ∉ focalSegment P.rho →
      RegularizedPotentialUpper (P.boundedApproximation m) (D.boundedApproximation m)
        S z (horizontalEllipticPotential P.rho z)) : Section3RemainingInputs P D S :=
  ⟨gaussianPressureLower_of_supportedPermanent hPerm S (norm_nonneg P.tau) P.tau_lt_one,hReg⟩

theorem pointwiseExpectedPotential_of_permanent_regularizedUpper (hPerm : SupportedPermanentLower)
    (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (hReg : ∀ (m : ℕ) (z : ℂ), z ∉ focalSegment P.rho →
      RegularizedPotentialUpper (P.boundedApproximation m) (D.boundedApproximation m)
        S z (horizontalEllipticPotential P.rho z)) : Obligations.PointwiseExpectedPotential P D S :=
  pointwiseExpectedPotential_of_pressure_regularizedUpper P D S
    (section3RemainingInputs_of_permanent_regularizedUpper hPerm P D S hReg)

theorem almostSureEllipticLaw_of_permanent_regularizedUpper (hPerm : SupportedPermanentLower)
    (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) (hτ : P.tau = (P.rho:ℂ))
    (hReg : ∀ (m : ℕ) (z : ℂ), z ∉ focalSegment P.rho →
      RegularizedPotentialUpper (P.boundedApproximation m) (D.boundedApproximation m)
        S z (horizontalEllipticPotential P.rho z)) : Obligations.AlmostSureEllipticLaw P D S :=
  almostSureEllipticLaw_of_pressure_regularizedUpper P D S hτ
    (section3RemainingInputs_of_permanent_regularizedUpper hPerm P D S hReg)

theorem almostSureEllipticLaw_of_rotated_permanent_regularizedUpper (hPerm : SupportedPermanentLower)
    (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (hReg : ∀ (m : ℕ) (z : ℂ), z ∉ focalSegment
      (P.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau)).rho →
      RegularizedPotentialUpper
        ((P.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau)).boundedApproximation m)
        ((D.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau)).boundedApproximation m)
        S z (horizontalEllipticPotential
          (P.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau)).rho z)) :
    Obligations.AlmostSureEllipticLaw P D S :=
  almostSureEllipticLaw_of_rotated_pressure_regularizedUpper P D S
    (section3RemainingInputs_of_permanent_regularizedUpper hPerm _ _ S hReg)

end EllipticLaw
