module

public import EllipticLaw.Section4.MeanPotentialDistance
public import EllipticLaw.Appendix.LocalL1Radius

/-! # Integer disks suffice for comparing the potentials of moving measures -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem localPotentialDistance_tendsto_of_integer (μ ν : ℕ → Measure ℂ)
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (hμ : ∀ n, ∃ B : ℝ, ∀ᵐ z ∂μ n, ‖z‖ ≤ B)
    (hν : ∀ n, ∃ B : ℝ, ∀ᵐ z ∂ν n, ‖z‖ ≤ B)
    (hLocal : ∀ k : ℕ, Tendsto (fun n => localPotentialDistance (μ n) (ν n) (k : ℝ)) atTop (nhds 0)) :
    ∀ T : ℝ, Tendsto (fun n => localPotentialDistance (μ n) (ν n) T) atTop (nhds 0) := by
  apply local_L1_real_radius_of_integer
    (fun n z => measureLogPotential (μ n) z - measureLogPotential (ν n) z) _ hLocal
  intro n k
  obtain ⟨B, hB⟩ := hμ n
  obtain ⟨C, hC⟩ := hν n
  exact (compact_measureLogPotential_local_integrable (μ n) hB _).sub
    (compact_measureLogPotential_local_integrable (ν n) hC _)

theorem ae_boundedLipschitzDist_tendsto_zero_of_local_potential_distance
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (μ : ℕ → Ω → Measure ℂ) (ν : ℕ → Measure ℂ)
    [∀ n ω, IsProbabilityMeasure (μ n ω)] [∀ n, IsProbabilityMeasure (ν n)]
    (hμ : ∀ n ω, ∃ B : ℝ, ∀ᵐ z ∂μ n ω, ‖z‖ ≤ B)
    (hν : ∀ n, ∃ B : ℝ, ∀ᵐ z ∂ν n, ‖z‖ ≤ B)
    (hLocal : ∀ᵐ ω ∂m, ∀ k : ℕ,
      Tendsto (fun n => localPotentialDistance (μ n ω) (ν n) (k : ℝ)) atTop (nhds 0))
    (hTight : UniformCutoffTight ν) :
    ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist (μ n ω) (ν n)) atTop (nhds 0) := by
  filter_upwards [hLocal] with ω hω
  exact boundedLipschitzDist_tendsto_zero_of_local_potential_distance
    (fun n => μ n ω) ν (fun n => hμ n ω) hν
    (localPotentialDistance_tendsto_of_integer (fun n => μ n ω) ν (fun n => hμ n ω) hν hω) hTight

end EllipticLaw.Section4
