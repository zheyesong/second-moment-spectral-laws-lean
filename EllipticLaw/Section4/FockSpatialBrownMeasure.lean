module
public import EllipticLaw.Section4.FockSpatialPotential
public import EllipticLaw.Section4.FockBrownCompactSupport

/-! # Brown-measure characterization for the literal concrete von Neumann model -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped Distributions
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Compact probability laws characterized by the literal regularized von Neumann trace-log.
The condition is almost everywhere, so no finite value is assigned at a logarithmic atom. -/
def IsSpatialBrownMeasure (S : Profile ι) (a : ι → ℂ) (ν : ProbabilityMeasure ℂ) : Prop :=
  (∃ R : ℝ, ∀ᵐ w ∂(ν : Measure ℂ), ‖w‖ ≤ R) ∧
    ∀ᵐ z ∂(volume : Measure ℂ), Tendsto
      (fun n : ℕ => fockSpatialRegularizedLogPotential S a (Real.exp (-(n : ℝ))) z)
      atTop (nhds (measureLogPotential ν z))

theorem fockBrownMeasure_isSpatialBrownMeasure (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    IsSpatialBrownMeasure S a (fockBrownMeasure S hS a) := by
  refine ⟨⟨fockBrownSupportRadius S a, fockBrownMeasure_ae_norm_le S hS a⟩, ?_⟩
  filter_upwards [ae_diagonalActivity_pos a] with z hz
  have hne (i : ι) : a i ≠ z := by
    intro he
    have h := hz i
    simp [diagonalActivity, he] at h
  exact fockBrownMeasure_spatial_cfc_limit_off_centers S hS a z hne
    potentialRecoveryRadius potentialRecoveryRadius_pos potentialRecoveryRadius_tendsto

theorem IsSpatialBrownMeasure.unique {S : Profile ι} {a : ι → ℂ} {μ ν : ProbabilityMeasure ℂ}
    (hμ : IsSpatialBrownMeasure S a μ) (hν : IsSpatialBrownMeasure S a ν) : μ = ν := by
  obtain ⟨⟨R, hR⟩, hμ⟩ := hμ
  obtain ⟨⟨T, hT⟩, hν⟩ := hν
  apply ProbabilityMeasure.toMeasure_injective
  apply logmoment_measure_eq_of_ae_potential_eq (μ : Measure ℂ) (ν : Measure ℂ)
    (compact_log_norm_square_integrable _ hR) (compact_log_norm_square_integrable _ hT)
  filter_upwards [hμ, hν] with z hμz hνz
  exact tendsto_nhds_unique hμz hνz

theorem existsUnique_spatialBrownMeasure (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    ∃! ν : ProbabilityMeasure ℂ, IsSpatialBrownMeasure S a ν :=
  ⟨fockBrownMeasure S hS a, fockBrownMeasure_isSpatialBrownMeasure S hS a,
    fun _ h => h.unique (fockBrownMeasure_isSpatialBrownMeasure S hS a)⟩

def fockSpatialZeroHeightRepresentative (S : Profile ι) (a : ι → ℂ) (z : ℂ) : ℝ :=
  if ∀ i, a i ≠ z then ⨅ t : ℝ, fockSpatialRegularizedLogPotential S a (Real.exp (-t)) z else 0

theorem fockSpatialZeroHeightRepresentative_eq (S : Profile ι) (a : ι → ℂ) :
    fockSpatialZeroHeightRepresentative S a = fockZeroHeightLogPotentialRepresentative S a := by
  funext z
  unfold fockSpatialZeroHeightRepresentative fockZeroHeightLogPotentialRepresentative
  simp_rw [fockSpatialRegularizedLogPotential_eq S a (Real.exp_pos _) z]

theorem fockSpatialBrownMeasure_distributional_laplacian (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    planarDistributionLaplacian (planeFunctionDistribution (fockSpatialZeroHeightRepresentative S a)) =
      (2 * Real.pi) • planeMeasureDistribution (fockBrownMeasure S hS a : Measure ℂ) := by
  rw [fockSpatialZeroHeightRepresentative_eq]
  exact fockBrownMeasure_distributional_laplacian S hS a

end EllipticLaw.Section4
