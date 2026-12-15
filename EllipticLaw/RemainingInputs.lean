module

public import EllipticLaw.AuxiliaryConvergence
public import EllipticLaw.ApproximationConvergence
public import EllipticLaw.RegularizedUpperLimit
public import EllipticLaw.Appendix.ApproximationStarIdentities

/-! # The actual pointwise Section 3 conclusion from the remaining mathematical inputs

This is a conditional theorem, not a proof of the three inputs. It records that
the lower Gaussian pressure, full-star small balls and Hermitized regularized
potential upper bounds suffice; the matrix, LSI and approximation machinery
between them and the conclusion is proved in this project.
-/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem pointwiseExpectedPotential_of_remaining_inputs (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (A : ℝ) (hA : 0 ≤ A)
    (hSf : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun w => starPolynomialEval P D c w / (starPaperM P D c : ℂ)) A (1 / 48))
    (hSg : ∀ (m n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall ((boundedStarSupportLaw P D m).starMeasure (Fin n))
        (fun w => starPolynomialEval P D c w / (starPaperM P D c : ℂ)) A (1 / 48))
    (hLower : Obligations.GaussianPressureLower S P.rho)
    (hReg : ∀ (m : ℕ) (z : ℂ), z ∉ focalSegment P.rho →
      RegularizedPotentialUpper (P.boundedApproximation m) (D.boundedApproximation m)
        S z (horizontalEllipticPotential P.rho z)) :
    Obligations.PointwiseExpectedPotential P D S := by
  intro hτ z hz
  have hz0 := ne_zero_of_not_mem_focalSegment P.rho hz
  apply boundedApproximation_expected_potential_transfer P D S.S
    (fun n => (S.stochastic n).symmetric) z hz0 (horizontalEllipticPotential P.rho z) A hA hSf hSg
  intro m
  obtain ⟨BP, hBP⟩ := P.boundedApproximation_bounded_support m
  obtain ⟨BD, hBD⟩ := D.boundedApproximation_bounded_support m
  obtain ⟨CP, hCP, hLP⟩ := P.boundedApproximation_logSobolev m
  obtain ⟨CD, hCD, hLD⟩ := D.boundedApproximation_logSobolev m
  have hFourth := bounded_law_fourthMoment_upper_of_regularized_potential
    (P.boundedApproximation m) (D.boundedApproximation m) hBP hBD hLP hLD
    S z hz0 (horizontalEllipticPotential P.rho z) (hReg m z hz)
  have hSBm (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ) (hc : c ≠ 0) :
      HasPowerSmallBall (starMeasure (P.boundedApproximation m) (D.boundedApproximation m) (Fin n))
        (fun w => starPolynomialEval (P.boundedApproximation m) (D.boundedApproximation m) c w /
          (starPaperM (P.boundedApproximation m) (D.boundedApproximation m) c : ℂ)) A (1 / 48) := by
    simpa only [starMeasure_boundedApproximation, starPolynomialEval_boundedApproximation,
      starPaperM_boundedApproximation] using! hSg m n c hc
  have hτm : (P.boundedApproximation m).tau = ((P.boundedApproximation m).rho : ℂ) := by
    rw [PairLaw.boundedApproximation_tau, PairLaw.boundedApproximation_rho]
    exact hτ
  have hzm : z ∉ focalSegment (P.boundedApproximation m).rho := by
    simpa only [PairLaw.boundedApproximation_rho] using! hz
  apply auxiliary_expected_potential_convergence (P.boundedApproximation m) (D.boundedApproximation m)
    S hτm z hzm A hA hSBm (horizontalEllipticPotential P.rho z) ?_ hFourth.1 hFourth.2
  simpa only [PairLaw.boundedApproximation_rho] using! hLower z hz

end EllipticLaw
