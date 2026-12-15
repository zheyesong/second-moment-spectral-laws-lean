module

public import EllipticLaw.Section4.PotentialRecoveryFromAEEq

/-! # A local pressure limit determines its limiting measure by positive densities -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def potentialDifferenceMeasure (p : ℂ → ℝ) (R : ℝ) : Measure ℂ :=
  (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal
    ((4 / (Real.pi * R ^ 2)) * (diskAverage R p z - p z)))

theorem potentialDifferenceMeasure_eq (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (p : ℂ → ℝ)
    (hp : p =ᵐ[(volume : Measure ℂ)] measureLogPotential ν) {R : ℝ} (hR : 0 < R) :
    potentialDifferenceMeasure p R = diskPotentialMeasure ν R :=
  (potential_difference_measure_recovery ν hLog p hp hR).symm

theorem potentialDifferenceMeasure_probability (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (p : ℂ → ℝ)
    (hp : p =ᵐ[(volume : Measure ℂ)] measureLogPotential ν) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (potentialDifferenceMeasure p R) := by
  rw [potentialDifferenceMeasure_eq ν hLog p hp hR]
  exact diskPotentialMeasure_probability ν hR

theorem local_pressure_limit_recovery (p : ℕ → ℂ → ℝ)
    (hp : ∀ n, PlanarLocallyIntegrable (p n))
    (μ : ℕ → ProbabilityMeasure ℂ)
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ T, Tendsto (fun n => planarLocalDistance (p n) (measureLogPotential (μ n)) T) atTop (nhds 0))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g) (hLocal : TendstoPlanarLocalL1 p g) :
    ∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      (∀ R : ℝ, 0 < R → IsProbabilityMeasure (potentialDifferenceMeasure g R)) ∧
      ∀ R : ℝ, 0 < R → potentialDifferenceMeasure g R = diskPotentialMeasure ν R := by
  obtain ⟨ν, hWeak, hLogν, hEq⟩ := weak_limit_of_local_pressure_limit p hp μ hLogμ hTail hApprox g hg hLocal
  exact ⟨ν, hWeak, hLogν, hEq,
    fun R hR => potentialDifferenceMeasure_probability (ν : Measure ℂ) hLogν g hEq hR,
    fun R hR => potentialDifferenceMeasure_eq (ν : Measure ℂ) hLogν g hEq hR⟩

def potentialDifferenceProbabilityMeasure (ν : ProbabilityMeasure ℂ)
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (p : ℂ → ℝ)
    (hp : p =ᵐ[(volume : Measure ℂ)] measureLogPotential ν) {R : ℝ} (hR : 0 < R) : ProbabilityMeasure ℂ :=
  ⟨potentialDifferenceMeasure p R, potentialDifferenceMeasure_probability (ν : Measure ℂ) hLog p hp hR⟩

theorem potentialDifferenceProbabilityMeasure_tendsto (ν : ProbabilityMeasure ℂ)
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (p : ℂ → ℝ)
    (hp : p =ᵐ[(volume : Measure ℂ)] measureLogPotential ν)
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hZero : Tendsto R atTop (nhds 0)) :
    Tendsto (fun n => potentialDifferenceProbabilityMeasure ν hLog p hp (hR n)) atTop (nhds ν) := by
  have he (n : ℕ) : potentialDifferenceProbabilityMeasure ν hLog p hp (hR n) =
      diskPotentialProbabilityMeasure (ν : Measure ℂ) (hR n) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact potentialDifferenceMeasure_eq (ν : Measure ℂ) hLog p hp (hR n)
  simp_rw [he]
  exact diskPotentialProbabilityMeasure_tendsto (ν : Measure ℂ) R hR hZero

end EllipticLaw.Section4
