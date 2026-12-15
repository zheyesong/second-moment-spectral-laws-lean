module

public import EllipticLaw.ConditionalLocalLimit
public import EllipticLaw.SpectralPotentialWeakLimit
public import EllipticLaw.RotationTransfer

/-! # The complete Section 3 assembly from the three remaining analytic input families

This proves the actual almost-sure weak-convergence conclusion under the explicit
pressure, full-star small-ball and regularized-potential hypotheses. The local
uniform-integrability and potential-to-measure implications are proved.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem almostSureEllipticLaw_of_remaining_inputs (P : PairLaw) (D : DiagonalLaw)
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
    : Obligations.AlmostSureEllipticLaw P D S := by
  intro Ω _ μ _ X hX hlaw
  have hh := ae_local_L1_empirical_potential_of_remaining_inputs P D S hτ A hA hSf hSg hLower hReg μ X hX hlaw
  have ht : ellipticMeasure P.tau = horizontalEllipticMeasure P.rho := by
    rw [hτ]
    exact ellipticMeasure_ofReal_nonneg (show 0 ≤ P.rho from norm_nonneg P.tau)
  rw [ht]
  filter_upwards [hh] with ω hω
  exact empirical_horizontal_weak_limit_of_local_potentials (fun n => X n ω)
    (norm_nonneg P.tau) P.tau_lt_one hω

/-- The three analytic input families left open by this formalization route. -/
def Section3AnalyticInputs (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧
    (∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun w => starPolynomialEval P D c w / (starPaperM P D c : ℂ)) A (1 / 48)) ∧
    (∀ (m n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall ((boundedStarSupportLaw P D m).starMeasure (Fin n))
        (fun w => starPolynomialEval P D c w / (starPaperM P D c : ℂ)) A (1 / 48)) ∧
    Obligations.GaussianPressureLower S P.rho ∧
    (∀ (m : ℕ) (z : ℂ), z ∉ focalSegment P.rho →
      RegularizedPotentialUpper (P.boundedApproximation m) (D.boundedApproximation m)
        S z (horizontalEllipticPotential P.rho z))

theorem almostSureEllipticLaw_of_analyticInputs (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (hτ : P.tau = (P.rho : ℂ)) (h : Section3AnalyticInputs P D S) :
    Obligations.AlmostSureEllipticLaw P D S := by
  obtain ⟨A, hA, hSf, hSg, hLower, hReg⟩ := h
  exact almostSureEllipticLaw_of_remaining_inputs P D S hτ A hA hSf hSg hLower hReg

theorem almostSureEllipticLaw_of_rotated_analyticInputs (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence)
    (h : Section3AnalyticInputs
      (P.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau))
      (D.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau)) S) :
    Obligations.AlmostSureEllipticLaw P D S := by
  apply almostSureEllipticLaw_of_horizontal_rotation P D S
  apply almostSureEllipticLaw_of_analyticInputs _ _ S _ h
  rw [PairLaw.rotate_rho]
  exact PairLaw.horizontal_rotation_tau P

end EllipticLaw
