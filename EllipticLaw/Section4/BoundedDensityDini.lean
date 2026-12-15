module

public import EllipticLaw.Section4.BoundedEntryApproximation
public import EllipticLaw.Section4.DiniPower
public import EllipticLaw.Appendix.PlanarLogKernel

/-! # Bounded planar density supplies the actual Dini entry hypothesis -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem boundedDensity_complex_powerSmallBall (μ : Measure ℂ) {D : ℝ≥0∞} (hDfin : D ≠ ∞)
    (hD : μ ≤ D • (volume : Measure ℂ)) (w : ℂ) :
    HasPowerSmallBall μ (fun z => z - w) (D.toReal * Real.pi) 2 := by
  intro r hr hr1
  calc
    _ ≤ (D • (volume : Measure ℂ)) {z | ‖z - w‖ ≤ r} := hD _
    _ = D * (volume : Measure ℂ) {z | ‖z - w‖ ≤ r} := rfl
    _ ≤ D * ENNReal.ofReal (Real.pi * r ^ (2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (planar_sub_smallBall w r hr hr1) zero_le
    _ = ENNReal.ofReal D.toReal * ENNReal.ofReal (Real.pi * r ^ (2 : ℝ)) := by
      rw [ENNReal.ofReal_toReal hDfin]
    _ = _ := by
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      congr 1
      ring

theorem hasDiniSmallBall_of_complex_boundedDensity (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {D : ℝ≥0∞} (hDfin : D ≠ ∞) (hD : μ ≤ D • (volume : Measure ℂ)) : HasDiniSmallBall μ :=
  hasDiniSmallBall_of_power μ (mul_nonneg ENNReal.toReal_nonneg Real.pi_pos.le) (by norm_num)
    (boundedDensity_complex_powerSmallBall μ hDfin hD)

theorem boundedEntryApproximation_dini (L : CenteredUnitLaw) (m : ℕ) :
    HasDiniSmallBall (boundedEntryApproximation L m).law := by
  obtain ⟨D, hDfin, hD⟩ := boundedEntryApproximation_boundedDensity L m
  exact hasDiniSmallBall_of_complex_boundedDensity _ hDfin hD

def boundedEntryApproximationInput (L : CenteredUnitLaw) (m : ℕ) : EntryLaw where
  toCenteredUnitLaw := boundedEntryApproximation L m
  dini := boundedEntryApproximation_dini L m

end EllipticLaw.Section4
