module

public import EllipticLaw.Appendix.IndependentCoordinateMaps
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Moving a finite-dimensional support law to orthonormal real coordinates

The coordinate map preserves volume, so bounded density transfers with the same
constant. Probability, integrability, Lp bounds and integrals transfer as well.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def orthonormalCoordinates : E ≃ₗᵢ[ℝ] Coordinates (Module.finrank ℝ E) :=
  (stdOrthonormalBasis ℝ E).repr

def orthonormalCoordinateLaw (μ : Measure E) : Measure (Coordinates (Module.finrank ℝ E)) :=
  μ.map (orthonormalCoordinates E)

theorem orthonormalCoordinates_measurePreserving (μ : Measure E) :
    MeasurePreserving (orthonormalCoordinates E) μ (orthonormalCoordinateLaw E μ) :=
  ⟨(orthonormalCoordinates E).continuous.measurable,rfl⟩

theorem orthonormalCoordinates_symm_measurePreserving (μ : Measure E) :
    MeasurePreserving (orthonormalCoordinates E).symm (orthonormalCoordinateLaw E μ) μ :=
  MeasurePreserving.symm (orthonormalCoordinates E).toMeasurableEquiv
    (orthonormalCoordinates_measurePreserving E μ)

instance orthonormalCoordinateLaw_probability (μ : Measure E) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (orthonormalCoordinateLaw E μ) := by
  unfold orthonormalCoordinateLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (orthonormalCoordinates E).continuous.measurable.aemeasurable).mpr inferInstance

theorem orthonormalCoordinateLaw_density_bound (μ : Measure E) {C : ℝ≥0}
    (hμ : μ ≤ (C:ℝ≥0∞) • volume) : orthonormalCoordinateLaw E μ ≤ (C:ℝ≥0∞) • volume := by
  have hh := Measure.map_mono hμ (orthonormalCoordinates E).continuous.measurable
  rw [Measure.map_smul _ (orthonormalCoordinates E).continuous.measurable.aemeasurable,
    (orthonormalCoordinates E).measurePreserving.map_eq] at hh
  exact hh

theorem orthonormalCoordinateLaw_bounded_density (μ : Measure E)
    (hμ : ∃ C : ℝ≥0, μ ≤ (C:ℝ≥0∞) • volume) :
    ∃ C : ℝ≥0, orthonormalCoordinateLaw E μ ≤ (C:ℝ≥0∞) • volume := by
  obtain ⟨C,hC⟩ := hμ
  exact ⟨C,orthonormalCoordinateLaw_density_bound E μ hC⟩

theorem orthonormalCoordinateLaw_memLp {F : Type*} [NormedAddCommGroup F]
    (μ : Measure E) {f : E → F} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (fun x => f ((orthonormalCoordinates E).symm x)) p (orthonormalCoordinateLaw E μ) :=
  hf.comp_measurePreserving (orthonormalCoordinates_symm_measurePreserving E μ)

theorem orthonormalCoordinateLaw_integrable {F : Type*} [NormedAddCommGroup F]
    (μ : Measure E) {f : E → F} (hf : Integrable f μ) :
    Integrable (fun x => f ((orthonormalCoordinates E).symm x)) (orthonormalCoordinateLaw E μ) :=
  (orthonormalCoordinates_symm_measurePreserving E μ).integrable_comp_of_integrable hf

theorem orthonormalCoordinateLaw_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    (∫ x, f ((orthonormalCoordinates E).symm x) ∂orthonormalCoordinateLaw E μ)=∫ x, f x ∂μ :=
  integral_comp_measurePreserving (orthonormalCoordinates_symm_measurePreserving E μ) hf

end EllipticLaw
