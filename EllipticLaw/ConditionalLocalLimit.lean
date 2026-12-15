module

public import EllipticLaw.LocalPotentialConvergence

/-! # Conditional almost-sure local L1 convergence of actual empirical potentials

Uniform local square bounds and the resulting uniform integrability are proved.
The three remaining mathematical input families are explicit hypotheses.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ae_local_L1_empirical_potential_of_remaining_inputs (P : PairLaw) (D : DiagonalLaw)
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
    ∀ᵐ ω ∂μ, ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |(∫ w, Real.log ‖z - w‖ ∂empiricalEigenvalueMeasure (X n ω)) - horizontalEllipticPotential P.rho z|)
        atTop (nhds 0) := by
  have hExpected := pointwiseExpectedPotential_of_remaining_inputs P D S A hA hSf hSg hLower hReg
  exact ae_integer_disk_L1_empirical_potential_from_expected P D S hτ hExpected A hA hSf μ X hX hlaw

end EllipticLaw
