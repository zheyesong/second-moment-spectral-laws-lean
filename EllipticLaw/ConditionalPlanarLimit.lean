module

public import EllipticLaw.PlanarAlmostSure
public import EllipticLaw.Appendix.PlanarSpectralPotential

/-! # Conditional planar logarithmic-potential limit for the actual matrix laws

This theorem names the three mathematical inputs still needed by this route.
It concludes almost-sure, planar almost-everywhere convergence of empirical
logarithmic potentials. The passage to weak spectral convergence is separate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ae_planar_empirical_potential_of_remaining_inputs (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau = (P.rho : ℂ)) (A : ℝ) (hA : 0 ≤ A)
    (hSf : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun w => starPolynomialEval P D c w / (starPaperM P D c : ℂ)) A (1 / 48))
    (hSg : ∀ (m n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall ((boundedStarSupportLaw P D m).starMeasure (Fin n))
        (fun w => starPolynomialEval P D c w / (starPaperM P D c : ℂ)) A (1 / 48))
    (hLower : Obligations.GaussianPressureLower S P.rho)
    (hReg : ∀ (m : ℕ) (z : ℂ), z ∉ focalSegment P.rho →
      RegularizedPotentialUpper (P.boundedApproximation m) (D.boundedApproximation m)
        S z (horizontalEllipticPotential P.rho z))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S.S n)) (sampleMeasure P D (n + 1))) :
    ∀ᵐ w ∂μ, ∀ᵐ z ∂(volume : Measure ℂ),
      Tendsto (fun n => ∫ v, Real.log ‖z - v‖ ∂empiricalEigenvalueMeasure (X n w))
        atTop (nhds (horizontalEllipticPotential P.rho z)) := by
  have hExpected := pointwiseExpectedPotential_of_remaining_inputs P D S A hA hSf hSg hLower hReg
  have hh := ae_planar_potential_convergence_from_expected P D S hτ hExpected A hA hSf μ X hX hlaw
  filter_upwards [hh] with w hw
  exact ae_empirical_potential_convergence_of_normalizedLogDet (fun n => X n w) _ hw

end EllipticLaw
