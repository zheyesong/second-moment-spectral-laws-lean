module

public import EllipticLaw.Appendix.CenteredLaws
public import EllipticLaw.Appendix.CenteringBounds

/-! # Appendix A.5: linear observables and products under the centered support law -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem linear_coordinateMean (μ : Measure (Coordinates d))
    (hμ : Integrable (fun x : Coordinates d => x) μ) (L : Coordinates d →L[ℝ] ℂ) :
    L (coordinateMean μ) = ∫ x, L x ∂μ := (L.integral_comp_comm hμ).symm

theorem linear_centerCoordinates (μ : Measure (Coordinates d))
    (hμ : Integrable (fun x : Coordinates d => x) μ) (L : Coordinates d →L[ℝ] ℂ) (x : Coordinates d) :
    L (centerCoordinates μ x) = L x - ∫ y, L y ∂μ := by
  rw [centerCoordinates, map_sub, linear_coordinateMean μ hμ L]

theorem centeredCoordinateLaw_linear_memLp (μ : Measure (Coordinates d)) [IsFiniteMeasure μ]
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) (L : Coordinates d →L[ℝ] ℂ) :
    MemLp L 2 (centeredCoordinateLaw μ) :=
  (centeredCoordinateLaw_memLp μ hμ).continuousLinearMap_comp L

theorem centeredCoordinateLaw_linear_centered (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) (L : Coordinates d →L[ℝ] ℂ) :
    (∫ x, L x ∂centeredCoordinateLaw μ) = 0 := by
  rw [L.integral_comp_comm ((centeredCoordinateLaw_memLp μ hμ).integrable (by norm_num)),
    centeredCoordinateLaw_centered μ hμ, map_zero]

theorem centeredCoordinateLaw_product_memLp (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) (L K : Coordinates d →L[ℝ] ℂ)
    (hLK : MemLp (fun x => L x * K x) 2 μ) :
    MemLp (fun x => L x * K x) 2 (centeredCoordinateLaw μ) := by
  unfold centeredCoordinateLaw
  apply (memLp_map_measure_iff (by fun_prop)
    (centerCoordinates_continuous μ).measurable.aemeasurable).mpr
  have h := memLp_centered_product μ (hμ.continuousLinearMap_comp L) (hμ.continuousLinearMap_comp K)
    hLK (∫ x, L x ∂μ) (∫ x, K x ∂μ)
  have he : (fun x => (L x - ∫ y, L y ∂μ) * (K x - ∫ y, K y ∂μ)) =
      (fun x => L (centerCoordinates μ x) * K (centerCoordinates μ x)) := by
    funext x
    simp only [linear_centerCoordinates μ (hμ.integrable (by norm_num))]
  rw [he] at h
  exact h

theorem centeredCoordinateLaw_linear_square_integral (μ : Measure (Coordinates d))
    (hμ : Integrable (fun x : Coordinates d => x) μ) (L : Coordinates d →L[ℝ] ℂ) :
    (∫ x, ‖L x‖ ^ 2 ∂centeredCoordinateLaw μ) = ∫ x, ‖L x - ∫ y, L y ∂μ‖ ^ 2 ∂μ := by
  unfold centeredCoordinateLaw
  rw [integral_map (centerCoordinates_continuous μ).measurable.aemeasurable (by fun_prop)]
  simp only [linear_centerCoordinates μ hμ]

theorem centeredCoordinateLaw_product_square_integral (μ : Measure (Coordinates d))
    (hμ : Integrable (fun x : Coordinates d => x) μ) (L K : Coordinates d →L[ℝ] ℂ) :
    (∫ x, ‖L x * K x‖ ^ 2 ∂centeredCoordinateLaw μ) =
      ∫ x, ‖(L x - ∫ y, L y ∂μ) * (K x - ∫ y, K y ∂μ)‖ ^ 2 ∂μ := by
  unfold centeredCoordinateLaw
  rw [integral_map (centerCoordinates_continuous μ).measurable.aemeasurable (by fun_prop)]
  simp only [linear_centerCoordinates μ hμ]

end EllipticLaw
