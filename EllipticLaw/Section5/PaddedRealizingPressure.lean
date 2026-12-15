module

public import EllipticLaw.Section5.RealizingProfileSequence

/-! # The realizing scalar pressure converges in every positive dimension -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem realizingProfile_scalar_pressure_eq (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0))
    (n : ℕ) (t : ℝ) :
    scalarPermanentPressure (realizingProfile ν n) t =
      (1 - (cyclePadding n : ℝ) / (n + 1 : ℝ)) *
        scalarPermanentPressure (realizingCycleProfile (m := cycleWidth n) ν (cycleLength n)) t +
      ((cyclePadding n : ℝ) / (n + 1 : ℝ)) * t := by
  change scalarPermanentPressure (fun i j => paddedCycleProfile ν n
    (paddedCycleEquiv n i) (paddedCycleEquiv n j)) t = _
  rw [scalarPermanentPressure_reindex]
  have hNonneg := (realizingCycleProfile_bounds (m := cycleWidth n) ν hBound hRatio (cycleLength n)).1
  have h := zeroPadded_scalar_pressure (κ := Fin (cyclePadding n))
    (realizingCycleProfile (m := cycleWidth n) ν (cycleLength n)) hNonneg t
  have hTotal : (cycleLength n + 1 : ℝ) * cycleWidth n + cyclePadding n = n + 1 := by
    exact_mod_cast cycle_dimension_identity n
  simpa only [paddedCycleProfile, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, hTotal] using h

theorem realizingProfile_pressure_tendsto (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) (t : ℝ) :
    Tendsto (fun n => scalarPermanentPressure (realizingProfile ν n) t)
      atTop (nhds (radialLogPressure ν t)) := by
  have hc := realizing_cycle_pressure_tendsto ν hBound hRatio cycleWidth cycleLength
    cycleWidth_tendsto cycleLength_tendsto t
  have hp := cyclePadding_ratio_tendsto
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hComb := ((hOne.sub hp).mul hc).add (hp.mul_const t)
  simp only [sub_zero, one_mul, zero_mul, add_zero] at hComb
  apply hComb.congr'
  exact Eventually.of_forall (fun n => (realizingProfile_scalar_pressure_eq ν hBound hRatio n t).symm)

end EllipticLaw.Section5
