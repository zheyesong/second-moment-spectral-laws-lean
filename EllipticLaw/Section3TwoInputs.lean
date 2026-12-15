module

public import EllipticLaw.ConditionalEllipticLaw
public import EllipticLaw.Appendix.StarSmallBallTheorem

/-! # Section 3 now reduces to pressure and Hermitized regularized upper bounds

The full-star small-ball input is discharged by the actual Appendix A.3 theorem,
with one constant for the original law and every constructed bounded approximation.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def Section3RemainingInputs (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) : Prop :=
  Obligations.GaussianPressureLower S P.rho ∧
    ∀ (m : ℕ) (z : ℂ), z ∉ focalSegment P.rho →
      RegularizedPotentialUpper (P.boundedApproximation m) (D.boundedApproximation m)
        S z (horizontalEllipticPotential P.rho z)

theorem section3AnalyticInputs_of_remaining (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (h : Section3RemainingInputs P D S) : Section3AnalyticInputs P D S := by
  obtain ⟨A,hA,hSf,hSg⟩ := original_and_bounded_star_smallBall P D
  exact ⟨A,hA,hSf,hSg,h.1,h.2⟩

theorem pointwiseExpectedPotential_of_pressure_regularizedUpper (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (h : Section3RemainingInputs P D S) :
    Obligations.PointwiseExpectedPotential P D S := by
  obtain ⟨A,hA,hSf,hSg⟩ := original_and_bounded_star_smallBall P D
  exact pointwiseExpectedPotential_of_remaining_inputs P D S A hA hSf hSg h.1 h.2

theorem almostSureEllipticLaw_of_pressure_regularizedUpper (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau = (P.rho:ℂ)) (h : Section3RemainingInputs P D S) :
    Obligations.AlmostSureEllipticLaw P D S :=
  almostSureEllipticLaw_of_analyticInputs P D S hτ (section3AnalyticInputs_of_remaining P D S h)

theorem almostSureEllipticLaw_of_rotated_pressure_regularizedUpper (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence)
    (h : Section3RemainingInputs
      (P.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau))
      (D.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau)) S) :
    Obligations.AlmostSureEllipticLaw P D S :=
  almostSureEllipticLaw_of_rotated_analyticInputs P D S (section3AnalyticInputs_of_remaining _ _ S h)

end EllipticLaw
