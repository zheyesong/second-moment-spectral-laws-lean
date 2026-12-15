module

public import EllipticLaw.Section4.UniformDiskPressureTails

/-! # Tightness follows from local pressure comparison and the proved row-tail bounds -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem uniformCutoffTight_of_pressure_comparison (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hUpper : UniformPressureQuadraticUpper S a)
    (hTail : UniformPressureTails S a) (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, ∃ B : ℝ, ∀ᵐ w ∂ν n, ‖w‖ ≤ B)
    (hPressure : ∀ T : ℝ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    UniformCutoffTight ν := by
  intro η hη
  obtain ⟨R, hR₁, hN⟩ := uniform_disk_pressure_excess_small S a hUpper hTail (η / 8) (by linarith)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR₁
  refine ⟨R, ?_⟩
  have hErr : Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) R / (Real.pi * R ^ 2))
      atTop (nhds 0) := by
    simpa only [zero_div] using! (hPressure R).div_const (Real.pi * R ^ 2)
  filter_upwards [hN, hErr.eventually (eventually_lt_nhds (show 0 < η / 8 by linarith))] with n hn hen
  obtain ⟨B, hB⟩ := hν n
  have hh := cutoffDeficit_pressure_bound (S.S n) (a n) (S.nonneg n) (ν n) hB hR
  linarith

theorem uniformCutoffTight_of_row_tails_pressure (S : GeneralProfileSequence)
    (hTail : HasLogarithmicRowTails S) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, ∃ B : ℝ, ∀ᵐ w ∂ν n, ‖w‖ ≤ B)
    (hPressure : ∀ T : ℝ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    UniformCutoffTight ν :=
  uniformCutoffTight_of_pressure_comparison S a
    (uniformPressureQuadraticUpper_of_row_tails S hTail a hA)
    (uniformPressureTails_of_row_tails S hTail a hA) ν hν hPressure

theorem uniformCutoffTight_of_rescaled_row_tails_pressure (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hTail : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, ∃ B : ℝ, ∀ᵐ w ∂ν n, ‖w‖ ≤ B)
    (hPressure : ∀ T : ℝ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    UniformCutoffTight ν := by
  have hQuad := uniformPressureQuadraticUpper_of_bounded_rescaling S r c hr hc a
    (uniformPressureQuadraticUpper_of_row_tails (S.rescale r c) hTail a hA) hCost.bddAbove_range
  have hT := uniformPressureTails_of_vanishing_rescaling S r c hr hc a
    (uniformPressureTails_of_row_tails (S.rescale r c) hTail a hA) hCost
  exact uniformCutoffTight_of_pressure_comparison S a hQuad hT ν hν hPressure

end EllipticLaw.Section4
