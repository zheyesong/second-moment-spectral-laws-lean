module

public import EllipticLaw.Section4.BoundedDensityDini
public import EllipticLaw.Appendix.CircularGaussianLaw

/-! # A concrete bounded Dini entry law for deterministic existence constructions -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def diagonalCenteredUnitLaw (D : DiagonalLaw) : CenteredUnitLaw where
  law := Measure.map D.label D.law
  probability := (Measure.isProbabilityMeasure_map_iff D.label.continuous_of_finiteDimensional.measurable.aemeasurable).mpr inferInstance
  memLp := by
    apply (memLp_map_measure_iff aestronglyMeasurable_id D.label.continuous_of_finiteDimensional.measurable.aemeasurable).mpr
    exact (memLp_two_iff_integrable_sq_norm D.label.continuous_of_finiteDimensional.measurable.aestronglyMeasurable).mpr D.square_integrable
  centered := by
    exact (integral_map (f := fun z : ℂ => z)
      D.label.continuous_of_finiteDimensional.measurable.aemeasurable (by fun_prop)).trans D.centered
  variance := by
    exact (integral_map (f := fun z : ℂ => ‖z‖^2)
      D.label.continuous_of_finiteDimensional.measurable.aemeasurable (by fun_prop)).trans D.variance

def concreteReferenceEntryLaw : EntryLaw :=
  boundedEntryApproximationInput (diagonalCenteredUnitLaw gaussianDiagonalLaw) 0

theorem concreteReferenceEntryLaw_bounded :
    ∃ B : ℝ, ∀ᵐ z ∂concreteReferenceEntryLaw.law, ‖z‖ ≤ B :=
  boundedEntryApproximation_bounded (diagonalCenteredUnitLaw gaussianDiagonalLaw) 0

end EllipticLaw.Section4
