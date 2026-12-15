module

public import EllipticLaw.Section5.PermanentPressureProfileOrder
public import EllipticLaw.Section5.SymmetricBrownPotentialPerturbation

/-! # The symmetric sandwich transfers the mean-profile limit to the original pressure -/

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

theorem permanent_local_limit_of_brown_transfer (S T : GeneralProfileSequence)
    (hDiffT : VanishingMaxEntry T) (hRowsT : HasLogarithmicRowTails T)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1
      (fun n => measureLogPotential (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) g)
    (hClose : ∀ R, Tendsto (fun n => planarLocalDistance
      (measureLogPotential (fockBrownMeasure (S.S n) (S.nonneg n) (a n)))
      (measureLogPotential (fockBrownMeasure (T.S n) (T.nonneg n) (a n))) R) atTop (nhds 0)) :
    TendstoPlanarLocalL1 (fun n => permanentPressure (T.S n) (a n)) g := by
  have hS (n : ℕ) := logmoment_measureLogPotential_local_integrable
    (fockBrownMeasure (S.S n) (S.nonneg n) (a n) : Measure ℂ)
    (fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n))
  have hT (n : ℕ) := logmoment_measureLogPotential_local_integrable
    (fockBrownMeasure (T.S n) (T.nonneg n) (a n) : Measure ℂ)
    (fockBrownMeasure_logMoment (T.S n) (T.nonneg n) (a n))
  have hTLocal := tendstoPlanarLocalL1_of_triangle _ _ g hT hS hg
    (fun R => by simpa only [planarLocalDistance_symm] using hClose R) hLocal
  exact tendstoPlanarLocalL1_of_triangle _ _ g
    (fun n => permanentPressure_planarLocallyIntegrable (T.S n) (T.nonneg n) (a n)) hT hg
    (permanentPressure_fockBrown_tendsto T hDiffT (row_tails_imply_bounded_log_row_average T hRowsT) a)
    hTLocal

theorem asymmetric_pressure_limit_of_mean_brown_limit (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hAsym : AsymptoticallySymmetric S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M) (hCols : ∀ n j, (∑ i, S.S n i j) ≤ M)
    (ha : ∀ n i, ‖a n i‖ ≤ A) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto (fun n => fockBrownMeasure ((meanSymmetricSequence S).S n)
      ((meanSymmetricSequence S).nonneg n) (a n)) atTop (nhds ν)) :
    Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν ∧
      TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) (measureLogPotential ν) := by
  let B := meanSymmetricSequence S
  let L := lowerSymmetricSequence S
  let U := upperSymmetricSequence S
  have hSymB : ∀ n i j, B.S n i j = B.S n j i := fun n => meanSymmetricProfile_symmetric (S.S n)
  have hSymL : ∀ n i j, L.S n i j = L.S n j i := fun n => lowerSymmetricProfile_symmetric (S.S n)
  have hSymU : ∀ n i j, U.S n i j = U.S n j i := fun n => upperSymmetricProfile_symmetric (S.S n)
  have hBRows : ∀ n i, (∑ j, B.S n i j) ≤ M := fun n =>
    meanSymmetricProfile_row_bound (S.S n) (hRows n) (hCols n)
  have hBRows2 : ∀ n i, (∑ j, B.S n i j) ≤ 2 * M := fun n i => (hBRows n i).trans (by linarith)
  have hLRows2 : ∀ n i, (∑ j, L.S n i j) ≤ 2 * M := fun n i =>
    (lowerSymmetricProfile_row_bound (S.S n) (hRows n) i).trans (by linarith)
  have hURows2 : ∀ n i, (∑ j, U.S n i j) ≤ 2 * M := fun n =>
    upperSymmetricProfile_row_bound (S.nonneg n) (hRows n) (hCols n)
  have hCaps := symmetric_sequences_vanishing S hDiff
  have hBTails := fockBrownMeasures_uniform_log_tails B hCaps.2.1
    (bounded_profile_rows_imply_log_tails B hM hBRows) a (bounded_diagonal_mean_square a hA ha)
  have hBLog (n : ℕ) := fockBrownMeasure_logMoment (B.S n) (B.nonneg n) (a n)
  have hLogν := weak_limit_logmoment_integrable _ ν hWeak hBLog hBTails
  have hLocalB : TendstoPlanarLocalL1
      (fun n => measureLogPotential (fockBrownMeasure (B.S n) (B.nonneg n) (a n)))
      (measureLogPotential ν) := weak_localPotentialDistance_tendsto_of_log_tails _ ν hWeak hBLog hLogν hBTails
  have hg := logmoment_measureLogPotential_local_integrable (ν : Measure ℂ) hLogν
  have hCloseL := symmetric_brown_potential_difference_tendsto B L hSymB hSymL
    (by positivity : 0 ≤ 2 * M) hA hBRows2 (symmetric_sequence_column_bound B hSymB hBRows2)
    hLRows2 (symmetric_sequence_column_bound L hSymL hLRows2) a ha
    (symmetric_sequence_average_gaps S hAsym).1
  have hCloseU := symmetric_brown_potential_difference_tendsto B U hSymB hSymU
    (by positivity : 0 ≤ 2 * M) hA hBRows2 (symmetric_sequence_column_bound B hSymB hBRows2)
    hURows2 (symmetric_sequence_column_bound U hSymU hURows2) a ha
    (symmetric_sequence_average_gaps S hAsym).2
  have hLimL := permanent_local_limit_of_brown_transfer B L hCaps.1
    (bounded_profile_rows_imply_log_tails L (by positivity : 0 ≤ 2 * M) hLRows2)
    a _ hg hLocalB hCloseL
  have hLimU := permanent_local_limit_of_brown_transfer B U hCaps.2.2
    (bounded_profile_rows_imply_log_tails U (by positivity : 0 ≤ 2 * M) hURows2)
    a _ hg hLocalB hCloseU
  refine ⟨hLogν, tendstoPlanarLocalL1_of_sandwich
    (fun n => permanentPressure (L.S n) (a n)) (fun n => permanentPressure (S.S n) (a n))
    (fun n => permanentPressure (U.S n) (a n)) (measureLogPotential ν) ?_ ?_ ?_ hg ?_ hLimL hLimU⟩
  · intro n; exact permanentPressure_planarLocallyIntegrable (L.S n) (L.nonneg n) (a n)
  · intro n; exact permanentPressure_planarLocallyIntegrable (S.S n) (S.nonneg n) (a n)
  · intro n; exact permanentPressure_planarLocallyIntegrable (U.S n) (U.nonneg n) (a n)
  · intro n; exact permanentPressure_symmetric_sandwich_ae (S.S n) (S.nonneg n) (a n)

end EllipticLaw.Section5
