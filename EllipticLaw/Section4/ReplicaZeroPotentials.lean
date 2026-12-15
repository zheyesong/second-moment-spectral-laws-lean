module

public import EllipticLaw.Section4.ReplicaZeroSample
public import EllipticLaw.Section4.RadialPotentialPressure

/-! # Actual polynomial zero potentials approximate the fixed operator trace-log -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev ReplicaZeroSample.site {S : Profile ι} {a : ι → ℂ} {n : ℕ} (D : ReplicaZeroSample S a n) :=
  Fin (replicationSubsequence ι D.index + 1)

def ReplicaZeroSample.profile {S : Profile ι} {a : ι → ℂ} {n : ℕ} (D : ReplicaZeroSample S a n) : Profile D.site :=
  replicatedProfileAt S (replicationSubsequence ι D.index)

def ReplicaZeroSample.diagonal {S : Profile ι} {a : ι → ℂ} {n : ℕ} (D : ReplicaZeroSample S a n) : D.site → ℂ :=
  replicatedDiagonalAt a (replicationSubsequence ι D.index)

def ReplicaZeroSample.matrix {S : Profile ι} {a : ι → ℂ} {n : ℕ} (D : ReplicaZeroSample S a n) : Matrix D.site D.site ℂ :=
  randomMatrix D.profile D.sample

def ReplicaZeroSample.zeroLaw {S : Profile ι} {a : ι → ℂ} {n : ℕ} (D : ReplicaZeroSample S a n) : ProbabilityMeasure ℂ :=
  zeroProbabilityMeasure (determinantPhases D.site) D.diagonal D.matrix

theorem ReplicaZeroSample.zeroLaw_compact {S : Profile ι} {a : ι → ℂ} {n : ℕ} (D : ReplicaZeroSample S a n) :
    ∃ C : ℝ, ∀ᵐ z ∂(D.zeroLaw : Measure ℂ), ‖z‖ ≤ C :=
  ⟨phaseRootRadius (determinantPhases D.site) D.diagonal D.matrix,
    zeroMeasure_ae_root_norm_bound (determinantPhases D.site) D.diagonal D.matrix⟩

theorem ReplicaZeroSample.zeroLaw_logMoment {S : Profile ι} {a : ι → ℂ} {n : ℕ} (D : ReplicaZeroSample S a n) :
    Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) (D.zeroLaw : Measure ℂ) := by
  obtain ⟨C,hC⟩ := D.zeroLaw_compact
  exact compact_log_norm_square_integrable _ hC

theorem ReplicaZeroSample.zeroLaw_locallyIntegrable {S : Profile ι} {a : ι → ℂ} {n : ℕ} (D : ReplicaZeroSample S a n) :
    PlanarLocallyIntegrable (measureLogPotential D.zeroLaw) :=
  logmoment_measureLogPotential_local_integrable _ D.zeroLaw_logMoment

theorem ReplicaZeroSample.potential_pressure_distance_eq {S : Profile ι} {a : ι → ℂ} {n : ℕ}
    (D : ReplicaZeroSample S a n) (T : ℝ) :
    planarLocalDistance (measureLogPotential D.zeroLaw) (permanentPressure D.profile D.diagonal) T =
      ∫ z in Metric.closedBall (0 : ℂ) T,
        phaseLogPressureError (determinantPhases D.site) D.profile D.diagonal (D.sample,z) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_normalizedLogPolynomial_eq_zeroMeasure_potential
    (determinantPhases D.site) D.diagonal D.matrix)] with z hz
  change |(∫ v, Real.log ‖z - v‖ ∂zeroMeasure (determinantPhases D.site) D.diagonal D.matrix) -
    permanentPressure D.profile D.diagonal z| = _
  rw [← hz]
  rfl

theorem ReplicaZeroSample.potential_pressure_distance_small {S : Profile ι} {a : ι → ℂ} {n : ℕ}
    (D : ReplicaZeroSample S a n) {T : ℝ} (hT : T ≤ (n : ℝ)) :
    planarLocalDistance (measureLogPotential D.zeroLaw) (permanentPressure D.profile D.diagonal) T ≤ 1 / (n + 1 : ℝ) := by
  rw [D.potential_pressure_distance_eq]
  have hi : IntegrableOn (fun z => phaseLogPressureError (determinantPhases D.site)
      D.profile D.diagonal (D.sample,z)) (Metric.closedBall (0 : ℂ) (n : ℝ)) := D.integrableError
  have h := setIntegral_mono_set hi (Eventually.of_forall (fun z => abs_nonneg
    (normalizedPhaseLog (determinantPhases D.site) D.diagonal D.matrix z - permanentPressure D.profile D.diagonal z)))
    (Eventually.of_forall (fun z hz => Metric.closedBall_subset_closedBall hT hz))
  exact h.trans D.smallError.le

theorem selectedReplicaZeroLaw_potential_tendsto (L : EntryLaw) (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    TendstoPlanarLocalL1 (fun n => measureLogPotential (chosenReplicaZeroSample L S hS a n).zeroLaw)
      (fockZeroHeightLogPotentialRepresentative S a) := by
  let D := fun n => chosenReplicaZeroSample L S hS a n
  refine tendstoPlanarLocalL1_of_triangle _
    (fun n => permanentPressure (D n).profile (D n).diagonal) _
    (fun n => (D n).zeroLaw_locallyIntegrable) ?_ ?_ ?_ ?_
  · intro n T
    exact (permanentPressure_integrableOn_ball _ _
      (replicatedProfileAt_nonneg S hS (replicationSubsequence ι (D n).index)) (T + 1)).mono_set
        (Metric.closedBall_subset_ball (by linarith))
  · intro T
    exact (fockZeroHeightLogPotentialRepresentative_integrableOn_ball S hS a (T + 1)).mono_set
      (Metric.closedBall_subset_ball (by linarith))
  · intro T
    have hTN : ∀ᶠ n : ℕ in atTop, T ≤ (n : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop T)
    exact squeeze_zero' (Eventually.of_forall (fun n => planarLocalDistance_nonneg _ _ _))
      (hTN.mono (fun n hn => (D n).potential_pressure_distance_small hn))
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro T
    exact (replicaPermanentPressure_tendsto_operatorPotential S hS a T).comp
      (chosenReplicaZeroSample_index_tendsto L S hS a)

end EllipticLaw.Section4
