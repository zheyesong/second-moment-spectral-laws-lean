module

public import EllipticLaw.Appendix.WeakMeasureFromPotentials
public import EllipticLaw.Appendix.CompactSpectralSupport
public import EllipticLaw.Appendix.PlanarSpectralPotential

/-! # The deterministic potential-to-weak-limit implication for actual empirical spectra -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem empirical_weak_limit_of_local_potentials
    (X : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hν : ∃ B : ℝ, ∀ᵐ w ∂ν, ‖w‖ ≤ B)
    (hKernelν : ∀ z : ℂ, Integrable (fun w => Real.log ‖z - w‖) ν)
    (hlocal : ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |(∫ w, Real.log ‖z - w‖ ∂empiricalEigenvalueMeasure (X n)) - measureLogPotential ν z|)
      atTop (nhds 0)) :
    ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => ∫ w, f w ∂empiricalEigenvalueMeasure (X n)) atTop (nhds (∫ w, f w ∂ν)) := by
  apply bounded_test_tendsto_of_local_potentials (fun n => empiricalEigenvalueMeasure (X n)) ν
    (fun n => empiricalEigenvalueMeasure_exists_ae_norm_bound (X n)) hν
    (fun n z => empiricalEigenvalueMeasure_integrable (X n) _) hKernelν
  exact hlocal

theorem empirical_horizontal_weak_limit_of_local_potentials
    (X : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlocal : ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |(∫ w, Real.log ‖z - w‖ ∂empiricalEigenvalueMeasure (X n)) - horizontalEllipticPotential ρ z|)
      atTop (nhds 0)) :
    ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => ∫ w, f w ∂empiricalEigenvalueMeasure (X n))
        atTop (nhds (∫ w, f w ∂horizontalEllipticMeasure ρ)) := by
  let : IsProbabilityMeasure (horizontalEllipticMeasure ρ) := horizontalEllipticMeasure_probability hρ hρ1
  exact empirical_weak_limit_of_local_potentials X (horizontalEllipticMeasure ρ)
    ⟨3, ae_horizontalEllipticMeasure_norm_le_three hρ hρ1⟩
    (horizontalEllipticPotential_integrable hρ hρ1) hlocal

end EllipticLaw
