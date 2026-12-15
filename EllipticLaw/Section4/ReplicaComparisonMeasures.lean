module

public import EllipticLaw.Section4.ReplicaZeroPotentials
public import EllipticLaw.Section4.ZeroProfilePressure

/-! # Placing selected zero measures on the full replicated sequence gives logarithmic tails -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def zeroAtomProbability : ProbabilityMeasure ℂ := ⟨Measure.dirac 0, inferInstance⟩

def replicaComparisonLaw (L : EntryLaw) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (n : ℕ) : ProbabilityMeasure ℂ :=
  if Fintype.card ι ∣ n + 1 then (chosenReplicaZeroSample L S hS a n).zeroLaw else zeroAtomProbability

theorem replicaComparisonLaw_compact (L : EntryLaw) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (n : ℕ) :
    ∃ C : ℝ, ∀ᵐ z ∂(replicaComparisonLaw L S hS a n : Measure ℂ), ‖z‖ ≤ C := by
  unfold replicaComparisonLaw
  split_ifs
  · exact (chosenReplicaZeroSample L S hS a n).zeroLaw_compact
  · refine ⟨0, ?_⟩
    simp [zeroAtomProbability]

theorem replicaComparisonLaw_logMoment (L : EntryLaw) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (n : ℕ) :
    Integrable (fun z : ℂ => Real.log (1 + ‖z‖^2)) (replicaComparisonLaw L S hS a n : Measure ℂ) := by
  obtain ⟨C,hC⟩ := replicaComparisonLaw_compact L S hS a n
  exact compact_log_norm_square_integrable _ hC

theorem replicaComparisonLaw_pressure_bound (L : EntryLaw) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (n : ℕ) (T : ℝ) :
    pressurePotentialDistance (replicatedProfileAt S n) (replicatedDiagonalAt a n)
      (replicaComparisonLaw L S hS a n) T ≤
    planarLocalDistance (permanentPressure (replicatedProfileAt S n) (replicatedDiagonalAt a n))
      (fockZeroHeightLogPotentialRepresentative (replicatedProfileAt S n) (replicatedDiagonalAt a n)) T +
    planarLocalDistance (fockZeroHeightLogPotentialRepresentative S a)
      (measureLogPotential (chosenReplicaZeroSample L S hS a n).zeroLaw) T := by
  by_cases h : Fintype.card ι ∣ n + 1
  · rw [replicaComparisonLaw, if_pos h, replicatedProfileAt_fockPotential S hS a n h]
    apply planarLocalDistance_triangle
    · exact (permanentPressure_integrableOn_ball _ _ (replicatedProfileAt_nonneg S hS n) (T + 1)).mono_set
        (Metric.closedBall_subset_ball (by linarith))
    · exact (fockZeroHeightLogPotentialRepresentative_integrableOn_ball S hS a (T + 1)).mono_set
        (Metric.closedBall_subset_ball (by linarith))
    · exact (chosenReplicaZeroSample L S hS a n).zeroLaw_locallyIntegrable T
  · have hz : pressurePotentialDistance (replicatedProfileAt S n) (replicatedDiagonalAt a n)
        (replicaComparisonLaw L S hS a n) T = 0 := by
      rw [replicaComparisonLaw, if_neg h, replicatedProfileAt, dif_neg h, replicatedDiagonalAt, dif_neg h]
      change (∫ z in Metric.closedBall (0 : ℂ) T,
        |permanentPressure (0 : Profile (Fin (n + 1))) (fun _ => 0) z -
          measureLogPotential (Measure.dirac (0 : ℂ)) z|) = 0
      simp only [permanentPressure_zeroProfile_zeroField, measureLogPotential_dirac_zero,
        sub_self, abs_zero, integral_zero]
    rw [hz]
    exact add_nonneg (planarLocalDistance_nonneg _ _ _) (planarLocalDistance_nonneg _ _ _)

theorem replicaComparisonLaw_pressure_tendsto (L : EntryLaw) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (T : ℝ) :
    Tendsto (fun n => pressurePotentialDistance (replicatedProfileAt S n) (replicatedDiagonalAt a n)
      (replicaComparisonLaw L S hS a n) T) atTop (nhds 0) := by
  have hP := planarLocalDistance_permanent_fock_tendsto (replicatedProfileSequence S hS)
    (replicatedProfileSequence_diffuse S hS) (replicatedProfileSequence_bounded_log_rows S hS)
    (replicatedDiagonalAt a) T
  change Tendsto (fun n => planarLocalDistance
    (permanentPressure (replicatedProfileAt S n) (replicatedDiagonalAt a n))
    (fockZeroHeightLogPotentialRepresentative (replicatedProfileAt S n) (replicatedDiagonalAt a n)) T)
      atTop (nhds 0) at hP
  have hU := selectedReplicaZeroLaw_potential_tendsto L S hS a T
  have he (n : ℕ) := planarLocalDistance_symm (fockZeroHeightLogPotentialRepresentative S a)
    (measureLogPotential (chosenReplicaZeroSample L S hS a n).zeroLaw) T
  have hU' : Tendsto (fun n => planarLocalDistance (fockZeroHeightLogPotentialRepresentative S a)
      (measureLogPotential (chosenReplicaZeroSample L S hS a n).zeroLaw) T) atTop (nhds 0) := by
    simp_rw [he]
    exact hU
  apply squeeze_zero (fun n => integral_nonneg (fun z => abs_nonneg _))
    (replicaComparisonLaw_pressure_bound L S hS a · T)
  simpa only [add_zero] using hP.add hU'

theorem replicaComparisonLaw_uniform_log_tails (L : EntryLaw) (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    UniformLogarithmicTails (fun n => (replicaComparisonLaw L S hS a n : Measure ℂ)) :=
  uniformLogarithmicTails_of_row_tails_pressure (replicatedProfileSequence S hS)
    (replicatedProfileSequence_row_tails S hS) (replicatedDiagonalAt a)
    (replicatedDiagonalAt_meanSquare_bdd a) (fun n => (replicaComparisonLaw L S hS a n : Measure ℂ))
    (replicaComparisonLaw_logMoment L S hS a) (replicaComparisonLaw_pressure_tendsto L S hS a)

end EllipticLaw.Section4
