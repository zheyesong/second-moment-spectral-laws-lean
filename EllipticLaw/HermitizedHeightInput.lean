module

public import EllipticLaw.Appendix.ExpectedPotentialFromHeightTrace
public import EllipticLaw.Appendix.EllipticDysonHeightError
public import EllipticLaw.Section3RegularizedInput

/-! # Section 3 reduced to the positive-height Hermitized trace limit

The potential identification and height-integration step are proved. The only
hypothesis below is the explicit convergence of the expected normalized Gram
resolvent trace for each bounded approximating law.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def HermitizedHeightTraceLimit (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) (z : ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → Tendsto (fun n => expectedRegularizedHeightTrace
    (sampleMeasure P D (n+1))
    (fun w => Matrix.scalar (Fin (n+1)) z-reciprocalMatrix P D (S.S n) w) η)
      atTop (nhds (ellipticDysonV P.rho z η))

theorem expected_regularizedPotential_limit_of_heightTrace (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (z : ℂ) (hTrace : HermitizedHeightTraceLimit P D S z)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => expectedRegularizedPotential (sampleMeasure P D (n+1))
      (fun w => Matrix.scalar (Fin (n+1)) z-reciprocalMatrix P D (S.S n) w) η)
      atTop (nhds (ellipticDysonPotential P.rho z η)) := by
  apply expected_regularizedPotential_tendsto_of_heightTrace
    (μ := fun n => sampleMeasure P D (n+1))
    (X := fun n w => Matrix.scalar (Fin (n+1)) z-reciprocalMatrix P D (S.S n) w)
    (fun n => measurable_const.sub (reciprocalMatrix_continuous P D (S.S n)).measurable)
    (fun n => characteristicShift_frobeniusSq_integrable (sampleMeasure P D (n+1))
      (reciprocalMatrix P D (S.S n)) (reciprocalMatrix_continuous P D (S.S n)).measurable
      (reciprocalMatrix_frobeniusSq_integrable P D (S.S n) (S.stochastic n).nonneg) z)
    (‖z‖^2+1) _ (norm_nonneg P.tau) P.tau_lt_one z hTrace hη
  intro n
  have hh := characteristicShift_expected_frobeniusSq_le (sampleMeasure P D (n+1))
    (reciprocalMatrix P D (S.S n)) (reciprocalMatrix_continuous P D (S.S n)).measurable
    (reciprocalMatrix_frobeniusSq_integrable P D (S.S n) (S.stochastic n).nonneg) z
  rw [reciprocalMatrix_expected_frobeniusSq P D (S.S n) (S.stochastic n),Fintype.card_fin] at hh
  convert hh using 1
  push_cast
  ring

theorem regularizedPotentialUpper_of_heightTrace (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (z : ℂ) (hTrace : HermitizedHeightTraceLimit P D S z) :
    RegularizedPotentialUpper P D S z (horizontalEllipticPotential P.rho z) := by
  intro η hη δ hδ
  have hlim := expected_regularizedPotential_limit_of_heightTrace P D S z hTrace hη
  have hu := ellipticDysonPotential_upper (norm_nonneg P.tau) P.tau_lt_one hη z
  change ellipticDysonPotential P.rho z η ≤ horizontalEllipticPotential P.rho z+η at hu
  have hh := (tendsto_order.mp hlim).2
    (horizontalEllipticPotential P.rho z+η+δ) (by linarith)
  filter_upwards [hh] with n hn
  exact hn.le

def Section3HeightTraceInput (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) : Prop :=
  ∀ (m : ℕ) (z : ℂ), z ∉ focalSegment P.rho →
    HermitizedHeightTraceLimit (P.boundedApproximation m) (D.boundedApproximation m) S z

theorem section3RegularizedInput_of_heightTrace (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hTrace : Section3HeightTraceInput P D S) : Section3RegularizedInput P D S := by
  intro m z hz
  have hh := regularizedPotentialUpper_of_heightTrace (P.boundedApproximation m)
    (D.boundedApproximation m) S z (hTrace m z hz)
  have hrho : (P.boundedApproximation m).rho = P.rho := by
    unfold PairLaw.rho
    rw [PairLaw.boundedApproximation_tau]
  rwa [hrho] at hh

theorem almostSureEllipticLaw_of_heightTrace (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau = (P.rho:ℂ)) (hTrace : Section3HeightTraceInput P D S) :
    Obligations.AlmostSureEllipticLaw P D S :=
  almostSureEllipticLaw_of_regularizedUpper P D S hτ
    (section3RegularizedInput_of_heightTrace P D S hTrace)

theorem almostSureEllipticLaw_of_rotated_heightTrace (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence)
    (hTrace : Section3HeightTraceInput
      (P.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau))
      (D.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau)) S) :
    Obligations.AlmostSureEllipticLaw P D S :=
  almostSureEllipticLaw_of_rotated_regularizedUpper P D S
    (section3RegularizedInput_of_heightTrace _ _ S hTrace)

end EllipticLaw
