module

public import EllipticLaw.Appendix.RegularizedApproximationTransport
public import EllipticLaw.Section3MomentTheorems

/-! # The regularized-potential upper input for every admissible pair law

Frobenius transport transfers the bounded-law upper input at each fixed positive
height, without a logarithmic Sobolev hypothesis on the original law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem expected_regularizedPotential_tendsto_proved (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ)) (S : ProfileSequence) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => expectedRegularizedPotential (sampleMeasure P D (n+1))
      (fun w => Matrix.scalar (Fin (n+1)) z-reciprocalMatrix P D (S.S n) w) η)
      atTop (nhds (ellipticDysonPotential P.rho z η)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hrate := (tendsto_order.mp (regularizedApproximationTransportRate_tendsto P D η)).2
    (δ/4) (by positivity)
  obtain ⟨m,hm⟩ := hrate.exists
  obtain ⟨BP,hP⟩ := P.boundedApproximation_bounded_support m
  obtain ⟨BD,hD⟩ := D.boundedApproximation_bounded_support m
  obtain ⟨CP,hCP,hLP⟩ := P.boundedApproximation_logSobolev m
  obtain ⟨CD,hCD,hLD⟩ := D.boundedApproximation_logSobolev m
  have hrho : (P.boundedApproximation m).rho=P.rho := by
    simp only [PairLaw.rho,PairLaw.boundedApproximation_tau]
  have hτm : (P.boundedApproximation m).tau=((P.boundedApproximation m).rho:ℂ) := by
    rw [PairLaw.boundedApproximation_tau,hrho]
    exact hτ
  have hlim := expected_regularizedPotential_limit_of_heightTrace (P.boundedApproximation m)
    (D.boundedApproximation m) S z
    (hermitizedHeightTraceLimit_bounded (P.boundedApproximation m) (D.boundedApproximation m)
      hτm hP hD hLP hLD S z) hη
  rw [hrho] at hlim
  filter_upwards [Metric.tendsto_nhds.mp hlim (δ/2) (by positivity)] with n hn
  have ht := boundedApproximation_expectedRegularizedPotential_transport P D m
    (Nat.succ_pos n) (S.S n) (S.stochastic n) z hη
  rw [Real.dist_eq] at hn ⊢
  change |(∫ w, regularizedLogDet (Matrix.scalar (Fin (n+1)) z-reciprocalMatrix
    (P.boundedApproximation m) (D.boundedApproximation m) (S.S n) w) η
      ∂sampleMeasure (P.boundedApproximation m) (D.boundedApproximation m) (n+1))-
        ellipticDysonPotential P.rho z η| < δ/2 at hn
  change |(∫ w, regularizedLogDet (Matrix.scalar (Fin (n+1)) z-reciprocalMatrix P D (S.S n) w) η
      ∂sampleMeasure P D (n+1))-ellipticDysonPotential P.rho z η| < δ
  have hh := abs_sub_le
    (∫ w, regularizedLogDet (Matrix.scalar (Fin (n+1)) z-reciprocalMatrix P D (S.S n) w) η
      ∂sampleMeasure P D (n+1))
    (∫ w, regularizedLogDet (Matrix.scalar (Fin (n+1)) z-reciprocalMatrix
      (P.boundedApproximation m) (D.boundedApproximation m) (S.S n) w) η
        ∂sampleMeasure (P.boundedApproximation m) (D.boundedApproximation m) (n+1))
    (ellipticDysonPotential P.rho z η)
  rw [abs_sub_comm] at ht
  linarith

theorem regularizedPotentialUpper_proved (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ)) (S : ProfileSequence) (z : ℂ) :
    RegularizedPotentialUpper P D S z (horizontalEllipticPotential P.rho z) := by
  intro η hη δ hδ
  have hrate := (tendsto_order.mp (regularizedApproximationTransportRate_tendsto P D η)).2
    (δ/2) (by positivity)
  obtain ⟨m,hm⟩ := hrate.exists
  obtain ⟨BP,hP⟩ := P.boundedApproximation_bounded_support m
  obtain ⟨BD,hD⟩ := D.boundedApproximation_bounded_support m
  obtain ⟨CP,hCP,hLP⟩ := P.boundedApproximation_logSobolev m
  obtain ⟨CD,hCD,hLD⟩ := D.boundedApproximation_logSobolev m
  have hrho : (P.boundedApproximation m).rho=P.rho := by
    simp only [PairLaw.rho,PairLaw.boundedApproximation_tau]
  have hτm : (P.boundedApproximation m).tau=((P.boundedApproximation m).rho:ℂ) := by
    rw [PairLaw.boundedApproximation_tau,hrho]
    exact hτ
  have hReg := regularizedPotentialUpper_bounded_proved (P.boundedApproximation m)
    (D.boundedApproximation m) hτm hP hD hLP hLD S z η hη (δ/2) (by positivity)
  rw [hrho] at hReg
  filter_upwards [hReg] with n hn
  have ht := boundedApproximation_expectedRegularizedPotential_transport P D m
    (Nat.succ_pos n) (S.S n) (S.stochastic n) z hη
  have hh := (abs_le.mp ht).1
  change (∫ w, regularizedLogDet (Matrix.scalar (Fin (n+1)) z-reciprocalMatrix P D (S.S n) w) η
    ∂sampleMeasure P D (n+1)) ≤ _
  linarith

end EllipticLaw
