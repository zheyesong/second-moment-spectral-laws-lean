module

public import EllipticLaw.Section4.ReplicatedProfileBounds
public import EllipticLaw.Section4.Proposition43

/-! # Replica permanent pressures converge to the fixed actual operator potential -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def replicaPermanentPressure (S : Profile ι) (a : ι → ℂ) (n : ℕ) : ℂ → ℝ :=
  permanentPressure (replicatedProfileAt S (replicationSubsequence ι n))
    (replicatedDiagonalAt a (replicationSubsequence ι n))

theorem replicaPermanentPressure_tendsto_operatorPotential (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    TendstoPlanarLocalL1 (replicaPermanentPressure S a) (fockZeroHeightLogPotentialRepresentative S a) := by
  intro T
  have h := (planarLocalDistance_permanent_fock_tendsto (replicatedProfileSequence S hS)
    (replicatedProfileSequence_diffuse S hS) (replicatedProfileSequence_bounded_log_rows S hS)
    (replicatedDiagonalAt a) T).comp (replicationSubsequence_tendsto (ι := ι))
  have he (n : ℕ) := replicatedProfileAt_fockPotential S hS a (replicationSubsequence ι n)
    (replicationSubsequence_divisible (ι := ι) n)
  change Tendsto (fun n => planarLocalDistance (replicaPermanentPressure S a n)
    (fockZeroHeightLogPotentialRepresentative (replicatedProfileAt S (replicationSubsequence ι n))
      (replicatedDiagonalAt a (replicationSubsequence ι n))) T) atTop (nhds 0) at h
  simp_rw [he] at h
  exact h

theorem replica_expected_log_pressure_small (L : EntryLaw) (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (E : Set ℂ)
    [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : PermutationPhases (Fin (replicationSubsequence ι n + 1)),
      Integrable (phaseLogPressureError w (replicatedProfileAt S (replicationSubsequence ι n))
        (replicatedDiagonalAt a (replicationSubsequence ι n)))
        ((sampleMeasure L.toCenteredUnitLaw (Fin (replicationSubsequence ι n + 1))).prod
          ((volume : Measure ℂ).restrict E)) ∧
      localLogPressureError L.toCenteredUnitLaw w (replicatedProfileAt S (replicationSubsequence ι n))
        (replicatedDiagonalAt a (replicationSubsequence ι n)) E < ε := by
  let P := replicatedProfileSequence S hS
  let D := PressureRescaling.ofLogRowTails P (replicatedProfileSequence_diffuse S hS)
    (replicatedProfileSequence_row_tails S hS)
  have h := dini_uniform_local_pressure_small L P D.row D.col D.row_nonneg D.col_nonneg
    D.bound_pos D.row_bound D.col_bound D.diffuse D.cost_bounded E ε hε
  filter_upwards [(replicationSubsequence_tendsto (ι := ι)).eventually h] with n hn
  intro w
  exact ⟨(hn w (replicatedDiagonalAt a _)).1, (hn w (replicatedDiagonalAt a _)).2.2⟩

end EllipticLaw.Section4
