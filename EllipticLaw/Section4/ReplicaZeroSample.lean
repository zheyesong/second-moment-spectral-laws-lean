module

public import EllipticLaw.Section4.ReplicatedPressureLimits
public import EllipticLaw.Section4.FiniteMeanSelection
public import EllipticLaw.Section4.DeterminantCorrespondence

/-! # Selecting actual finite random-matrix samples along increasingly large replicas -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

structure ReplicaZeroSample (S : Profile ι) (a : ι → ℂ) (n : ℕ) where
  index : ℕ
  index_ge : n ≤ index
  sample : SampleSpace (Fin (replicationSubsequence ι index + 1))
  integrableError : IntegrableOn (fun z => phaseLogPressureError
    (determinantPhases (Fin (replicationSubsequence ι index + 1)))
    (replicatedProfileAt S (replicationSubsequence ι index))
    (replicatedDiagonalAt a (replicationSubsequence ι index)) (sample,z)) (Metric.closedBall (0 : ℂ) (n : ℝ))
  smallError : (∫ z in Metric.closedBall (0 : ℂ) (n : ℝ), phaseLogPressureError
    (determinantPhases (Fin (replicationSubsequence ι index + 1)))
    (replicatedProfileAt S (replicationSubsequence ι index))
    (replicatedDiagonalAt a (replicationSubsequence ι index)) (sample,z)) < 1 / (n + 1 : ℝ)

theorem nonempty_replicaZeroSample (L : EntryLaw) (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (n : ℕ) : Nonempty (ReplicaZeroSample S a n) := by
  let E := Metric.closedBall (0 : ℂ) (n : ℝ)
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict E) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hSmall := replica_expected_log_pressure_small L S hS a E (ε := 1 / (n + 1 : ℝ)) (by positivity)
  obtain ⟨k, hkn, hk⟩ := ((eventually_ge_atTop n).and hSmall).exists
  obtain ⟨x,hxI,hx⟩ := exists_sample_local_pressure_error_lt L.toCenteredUnitLaw
    (determinantPhases (Fin (replicationSubsequence ι k + 1))) _ _ E
    (hk _).1 (hk _).2
  exact ⟨⟨k,hkn,x,hxI,hx⟩⟩

def chosenReplicaZeroSample (L : EntryLaw) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (n : ℕ) : ReplicaZeroSample S a n := Classical.choice (nonempty_replicaZeroSample L S hS a n)

theorem chosenReplicaZeroSample_index_tendsto (L : EntryLaw) (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    Tendsto (fun n => (chosenReplicaZeroSample L S hS a n).index) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  exact hn.trans (chosenReplicaZeroSample L S hS a n).index_ge

end EllipticLaw.Section4
