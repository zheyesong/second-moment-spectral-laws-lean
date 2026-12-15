module

public import EllipticLaw.Section4.ReplicaComparisonMeasures
public import EllipticLaw.Section4.ConcreteReferenceEntryLaw
public import EllipticLaw.Section4.PressureLimitExistence

/-! # Existence of a Brown probability measure characterized by the actual Fock trace-log

The measure is obtained from actual polynomial zero measures by Prokhorov
compactness and local logarithmic-potential convergence. No Brown-existence
or subharmonicity theorem is an input. The unique characterization refers to
the separately defined and identified CFC operator potential.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem uniformLogarithmicTails_comp {μ : ℕ → Measure ℂ} (hμ : UniformLogarithmicTails μ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : UniformLogarithmicTails (fun n => μ (φ n)) := by
  intro ε hε
  obtain ⟨R,hR,hN⟩ := hμ ε hε
  exact ⟨R,hR,hφ.eventually hN⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem exists_fockBrownMeasure_of_entryLaw (L : EntryLaw) (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    ∃ ν : ProbabilityMeasure ℂ, IsFockBrownMeasure S a ν := by
  let g := fockZeroHeightLogPotentialRepresentative S a
  let μ : ℕ → ProbabilityMeasure ℂ := fun n => replicaComparisonLaw L S hS a (replicationSubsequence ι n)
  have hg : PlanarLocallyIntegrable g := fun T =>
    (fockZeroHeightLogPotentialRepresentative_integrableOn_ball S hS a (T + 1)).mono_set
      (Metric.closedBall_subset_ball (by linarith))
  have hLog (n : ℕ) : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) (μ n : Measure ℂ) :=
    replicaComparisonLaw_logMoment L S hS a _
  have hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)) :=
    uniformLogarithmicTails_comp (replicaComparisonLaw_uniform_log_tails L S hS a)
      (replicationSubsequence_tendsto (ι := ι))
  have he (n : ℕ) : μ n = (chosenReplicaZeroSample L S hS a (replicationSubsequence ι n)).zeroLaw := by
    exact if_pos (replicationSubsequence_divisible (ι := ι) n)
  have hU (T : ℝ) : Tendsto (fun n => planarLocalDistance (measureLogPotential (μ n)) g T) atTop (nhds 0) := by
    simp_rw [he]
    exact (selectedReplicaZeroLaw_potential_tendsto L S hS a T).comp
      (replicationSubsequence_tendsto (ι := ι))
  have hApprox (T : ℝ) : Tendsto (fun n => planarLocalDistance g (measureLogPotential (μ n)) T) atTop (nhds 0) := by
    have hdist (n : ℕ) := planarLocalDistance_symm g (measureLogPotential (μ n)) T
    simp_rw [hdist]
    exact hU T
  have hConst : TendstoPlanarLocalL1 (fun _ : ℕ => g) g := by
    intro T
    simp [planarLocalDistance]
  obtain ⟨ν, _, hνLog, hνPot⟩ := weak_limit_of_local_pressure_limit (fun _ : ℕ => g)
    (fun _ => hg) μ hLog hTail hApprox g hg hConst
  exact ⟨ν, ⟨hνLog,hνPot⟩⟩

theorem exists_fockBrownMeasure (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    ∃ ν : ProbabilityMeasure ℂ, IsFockBrownMeasure S a ν :=
  exists_fockBrownMeasure_of_entryLaw concreteReferenceEntryLaw S hS a

def fockBrownMeasure (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) : ProbabilityMeasure ℂ :=
  Classical.choose (exists_fockBrownMeasure S hS a)

theorem fockBrownMeasure_characterization (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    IsFockBrownMeasure S a (fockBrownMeasure S hS a) := Classical.choose_spec (exists_fockBrownMeasure S hS a)

theorem fockBrownMeasure_unique (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ)
    {ν : ProbabilityMeasure ℂ} (hν : IsFockBrownMeasure S a ν) : ν = fockBrownMeasure S hS a :=
  hν.unique (fockBrownMeasure_characterization S hS a)

theorem fockBrownMeasure_logMoment (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) (fockBrownMeasure S hS a : Measure ℂ) :=
  (fockBrownMeasure_characterization S hS a).logMoment

theorem fockBrownMeasure_potential_ae (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    fockZeroHeightLogPotentialRepresentative S a =ᵐ[(volume : Measure ℂ)]
      measureLogPotential (fockBrownMeasure S hS a) := (fockBrownMeasure_characterization S hS a).potential

end EllipticLaw.Section4
