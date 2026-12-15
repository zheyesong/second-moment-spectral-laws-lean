module

public import EllipticLaw.Appendix.ReciprocalHeightTraceConvergence
public import EllipticLaw.HermitizedHeightInput

/-! # The completed Section 3 limit argument

The expected Hermitized height-trace input is proved for every constructed
bounded approximation. The earlier concentration, pressure, transport and
potential-to-measure theorems therefore give the actual almost-sure weak
elliptic law, including arbitrary dependence between dimensions and general
complex pair covariance.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem hermitizedHeightTraceLimit_bounded (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) : HermitizedHeightTraceLimit P D S z := by
  intro η hη
  exact expectedRegularizedHeightTrace_tendsto_bounded P D hτ hP hD hLP hLD S z hη

theorem section3HeightTraceInput_proved (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau=(P.rho:ℂ)) : Section3HeightTraceInput P D S := by
  intro m z hz
  obtain ⟨BP,hP⟩ := P.boundedApproximation_bounded_support m
  obtain ⟨BD,hD⟩ := D.boundedApproximation_bounded_support m
  obtain ⟨CP,hCP,hLP⟩ := P.boundedApproximation_logSobolev m
  obtain ⟨CD,hCD,hLD⟩ := D.boundedApproximation_logSobolev m
  apply hermitizedHeightTraceLimit_bounded (P.boundedApproximation m) (D.boundedApproximation m)
    _ hP hD hLP hLD S z
  simpa only [PairLaw.rho,PairLaw.boundedApproximation_tau] using! hτ

theorem section3RegularizedInput_proved (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau=(P.rho:ℂ)) : Section3RegularizedInput P D S :=
  section3RegularizedInput_of_heightTrace P D S (section3HeightTraceInput_proved P D S hτ)

theorem pointwiseExpectedPotential_proved (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) : Obligations.PointwiseExpectedPotential P D S := by
  intro hτ
  exact (pointwiseExpectedPotential_of_regularizedUpper P D S
    (section3RegularizedInput_proved P D S hτ)) hτ

theorem almostSureEllipticLaw_horizontal_proved (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau=(P.rho:ℂ)) : Obligations.AlmostSureEllipticLaw P D S :=
  almostSureEllipticLaw_of_heightTrace P D S hτ (section3HeightTraceInput_proved P D S hτ)

theorem almostSureEllipticLaw_proved (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) : Obligations.AlmostSureEllipticLaw P D S := by
  apply almostSureEllipticLaw_of_rotated_heightTrace P D S
  apply section3HeightTraceInput_proved
  rw [PairLaw.rotate_rho]
  exact P.horizontal_rotation_tau

end EllipticLaw
