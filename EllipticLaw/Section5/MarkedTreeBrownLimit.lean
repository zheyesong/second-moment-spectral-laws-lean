module

public import EllipticLaw.Section5.SymmetricSandwichPressureLimit

/-! # Corollary 5.2: the actual Brown laws converge under the stated marked-tree criterion -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1500000

theorem corollary52_brown_limit (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hAsym : AsymptoticallySymmetric S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M) (hCols : ∀ n j, (∑ i, S.S n i j) ≤ M)
    (ha : ∀ n i, ‖a n i‖ ≤ A) :
    ∃ ν : ProbabilityMeasure ℂ,
      Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν ∧
      TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) (measureLogPotential ν) := by
  let B := meanSymmetricSequence S
  have hBRows : ∀ n i, (∑ j, B.S n i j) ≤ M := fun n =>
    meanSymmetricProfile_row_bound (S.S n) (hRows n) (hCols n)
  have hBSym : ∀ n i j, B.S n i j = B.S n j i := fun n => meanSymmetricProfile_symmetric (S.S n)
  obtain ⟨ν, hBWeak⟩ := symmetric_markedTree_brown_weak_limit B
    (symmetric_sequences_vanishing S hDiff).2.1 a (markedTree_limits_mean_sequence S a hMarked)
    hBSym hM hA hBRows (symmetric_sequence_column_bound B hBSym hBRows) ha
  obtain ⟨hLogν, hLocal⟩ := asymmetric_pressure_limit_of_mean_brown_limit S hDiff hAsym
    a hM hA hRows hCols ha ν hBWeak
  have hTails := bounded_profile_rows_imply_log_tails S hM hRows
  have hDiag := bounded_diagonal_mean_square a hA ha
  have hWeak := (permanent_pressure_local_L1_criterion S a
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ν
    (fun n => fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)) hLogν
    (fockBrownMeasures_uniform_log_tails S hDiff hTails a hDiag)
    (permanentPressure_fockBrown_tendsto S hDiff
      (row_tails_imply_bounded_log_row_average S hTails) a)).mpr hLocal
  exact ⟨ν, hWeak, hLogν, hLocal⟩

end EllipticLaw.Section5
