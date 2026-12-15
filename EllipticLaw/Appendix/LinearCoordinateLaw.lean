module

public import EllipticLaw.Appendix.OrthonormalCoordinateLaw
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Finite-dimensional linear changes of support coordinates

An invertible real linear map sends volume to a finite multiple of volume.
Consequently it preserves the existence of a bounded density, without requiring
the coordinates to be orthonormal.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

def linearCoordinateMeasurableEquiv (e : E ≃ₗ[ℝ] F) : E ≃ᵐ F :=
  e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

theorem linearCoordinate_measurable (e : E ≃ₗ[ℝ] F) : Measurable e :=
  e.toContinuousLinearEquiv.continuous.measurable

theorem linearCoordinate_map_bounded_density (e : E ≃ₗ[ℝ] F) (μ : Measure E)
    (hμ : ∃ C : ℝ≥0, μ ≤ (C:ℝ≥0∞) • volume) :
    ∃ C : ℝ≥0, μ.map e ≤ (C:ℝ≥0∞) • volume := by
  obtain ⟨C,hC⟩ := hμ
  letI : Measure.IsAddHaarMeasure (Measure.map e (volume:Measure E)) :=
    e.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  let J := Measure.addHaarScalarFactor (Measure.map e (volume:Measure E)) (volume:Measure F)
  have hv : Measure.map e (volume:Measure E)=(J:ℝ≥0∞) • (volume:Measure F) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨C*J,?_⟩
  calc
    μ.map e ≤ Measure.map e ((C:ℝ≥0∞) • volume) := Measure.map_mono hC (linearCoordinate_measurable e)
    _ = (C:ℝ≥0∞) • Measure.map e volume :=
      Measure.map_smul _ (linearCoordinate_measurable e).aemeasurable
    _ = (C:ℝ≥0∞) • ((J:ℝ≥0∞) • volume) := congrArg (fun ν => (C:ℝ≥0∞) • ν) hv
    _ = ((C*J:ℝ≥0):ℝ≥0∞) • volume := by rw [smul_smul,ENNReal.coe_mul]

theorem linearCoordinate_memLp_map_iff {G : Type*} [NormedAddCommGroup G]
    (e : E ≃ₗ[ℝ] F) (μ : Measure E) (g : F → G) (p : ℝ≥0∞) :
    MemLp g p (μ.map e) ↔ MemLp (fun x => g (e x)) p μ :=
  (linearCoordinateMeasurableEquiv e).memLp_map_measure_iff

theorem linearCoordinate_integral_map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃ₗ[ℝ] F) (μ : Measure E) (g : F → G) :
    (∫ y, g y ∂μ.map e)=∫ x, g (e x) ∂μ :=
  integral_map_equiv (linearCoordinateMeasurableEquiv e) g

end EllipticLaw
