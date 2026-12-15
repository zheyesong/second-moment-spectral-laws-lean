module

public import EllipticLaw.Section4.LogMomentMeanComparison
public import EllipticLaw.Section4.LocalPotentialRadius

/-! # Integer-radius and almost-sure potential transfer with logarithmic moments -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem logmoment_localPotentialDistance_tendsto_of_integer (μ ν : ℕ → Measure ℂ)
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (hμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) (μ n))
    (hν : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) (ν n))
    (hLocal : ∀ k : ℕ, Tendsto (fun n => localPotentialDistance (μ n) (ν n) (k : ℝ)) atTop (nhds 0)) :
    ∀ T : ℝ, Tendsto (fun n => localPotentialDistance (μ n) (ν n) T) atTop (nhds 0) := by
  apply local_L1_real_radius_of_integer
    (fun n z => measureLogPotential (μ n) z - measureLogPotential (ν n) z) _ hLocal
  intro n k
  exact (logmoment_measureLogPotential_local_integrable (μ n) (hμ n) _).sub
    (logmoment_measureLogPotential_local_integrable (ν n) (hν n) _)

theorem logmoment_ae_boundedLipschitzDist_tendsto_zero_of_local_potential_distance
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (μ : ℕ → Ω → Measure ℂ) (ν : ℕ → Measure ℂ)
    [∀ n ω, IsProbabilityMeasure (μ n ω)] [∀ n, IsProbabilityMeasure (ν n)]
    (hμ : ∀ n ω, Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) (μ n ω))
    (hν : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) (ν n))
    (hLocal : ∀ᵐ ω ∂m, ∀ k : ℕ,
      Tendsto (fun n => localPotentialDistance (μ n ω) (ν n) (k : ℝ)) atTop (nhds 0))
    (hTight : UniformCutoffTight ν) :
    ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist (μ n ω) (ν n)) atTop (nhds 0) := by
  filter_upwards [hLocal] with ω hω
  exact logmoment_boundedLipschitzDist_tendsto_zero_of_local_potential_distance (fun n => μ n ω) ν
    (fun n => hμ n ω) hν (logmoment_localPotentialDistance_tendsto_of_integer
      (fun n => μ n ω) ν (fun n => hμ n ω) hν hω) hTight

end EllipticLaw.Section4
