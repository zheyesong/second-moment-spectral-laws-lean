module

public import EllipticLaw.Appendix.CovariancePositivity
public import EllipticLaw.Appendix.ConditionalDensity

/-! # Appendix A.5: centering a law on its fixed real support -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

def coordinateMean (μ : Measure (Coordinates d)) : Coordinates d := ∫ x, x ∂μ

def centerCoordinates (μ : Measure (Coordinates d)) (x : Coordinates d) : Coordinates d :=
  x - coordinateMean μ

def centeredCoordinateLaw (μ : Measure (Coordinates d)) : Measure (Coordinates d) :=
  Measure.map (centerCoordinates μ) μ

theorem centerCoordinates_continuous (μ : Measure (Coordinates d)) : Continuous (centerCoordinates μ) :=
  continuous_id.sub continuous_const

instance centeredCoordinateLaw_probability (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (centeredCoordinateLaw μ) := by
  exact (Measure.isProbabilityMeasure_map_iff (centerCoordinates_continuous μ).measurable.aemeasurable).mpr inferInstance

theorem centeredCoordinateLaw_density_bound (μ : Measure (Coordinates d))
    (C : ℝ≥0) (hC : μ ≤ (C : ℝ≥0∞) • volume) :
    centeredCoordinateLaw μ ≤ (C : ℝ≥0∞) • volume := by
  have h := Measure.map_mono hC (centerCoordinates_continuous μ).measurable
  have hv : Measure.map (centerCoordinates μ) (volume : Measure (Coordinates d)) = volume := by
    have he : centerCoordinates μ = (fun x => x + -coordinateMean μ) := by
      funext x
      exact sub_eq_add_neg x _
    rw [he]
    exact map_add_right_eq_self volume (-coordinateMean μ)
  rw [Measure.map_smul _ (centerCoordinates_continuous μ).measurable.aemeasurable, hv] at h
  exact h

theorem centeredCoordinateLaw_memLp (μ : Measure (Coordinates d)) [IsFiniteMeasure μ]
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) :
    MemLp (fun x : Coordinates d => x) 2 (centeredCoordinateLaw μ) := by
  unfold centeredCoordinateLaw
  apply (memLp_map_measure_iff aestronglyMeasurable_id
    (centerCoordinates_continuous μ).measurable.aemeasurable).mpr
  exact hμ.sub (memLp_const (coordinateMean μ))

theorem centeredCoordinateLaw_centered (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) :
    (∫ x : Coordinates d, x ∂centeredCoordinateLaw μ) = 0 := by
  unfold centeredCoordinateLaw
  rw [integral_map (f := fun x : Coordinates d => x)
    (centerCoordinates_continuous μ).measurable.aemeasurable aestronglyMeasurable_id]
  unfold centerCoordinates coordinateMean
  rw [integral_sub (hμ.integrable (by norm_num)) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

theorem coordinateMean_apply (μ : Measure (Coordinates d)) [IsFiniteMeasure μ]
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) (i : Fin d) :
    coordinateMean μ i = ∫ x : Coordinates d, x i ∂μ := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hμ.integrable (by norm_num))
  exact h.symm

theorem centeredCoordinateLaw_covariance (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) (i j : Fin d) :
    coordinateCovariance (centeredCoordinateLaw μ) i j = coordinateCovariance μ i j -
      coordinateMean μ i * coordinateMean μ j := by
  have hi := hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hj := hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hcov := covariance_eq_sub hi hj
  unfold coordinateCovariance centeredCoordinateLaw
  rw [integral_map (centerCoordinates_continuous μ).measurable.aemeasurable (by fun_prop)]
  simp only [centerCoordinates, PiLp.sub_apply, coordinateMean_apply μ hμ]
  exact hcov

end EllipticLaw
