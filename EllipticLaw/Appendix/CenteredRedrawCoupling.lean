module

public import EllipticLaw.Appendix.CenteredObservableLaws
public import EllipticLaw.Appendix.CenteredRedraw

/-! # Appendix A.5: the centered redraw as a coupling of coordinate laws -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

def centeredRedrawPair (μ : Measure (Coordinates d)) (E : Set (Coordinates d))
    (ω : Coordinates d × Coordinates d) : Coordinates d × Coordinates d :=
  (ω.1, centerCoordinates (cond μ E) (redrawState E ω))

def centeredRedrawCoupling (μ : Measure (Coordinates d)) (E : Set (Coordinates d)) :
    Measure (Coordinates d × Coordinates d) := Measure.map (centeredRedrawPair μ E) (redrawCoupling μ E)

theorem centeredRedrawPair_measurable (μ : Measure (Coordinates d)) (E : Set (Coordinates d))
    (hE : MeasurableSet E) : Measurable (centeredRedrawPair μ E) :=
  measurable_fst.prodMk ((centerCoordinates_continuous (cond μ E)).measurable.comp (measurable_redrawState E hE))

theorem centeredRedrawCoupling_fst (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (E : Set (Coordinates d)) (hE : MeasurableSet E) (hpos : μ E ≠ 0) :
    Measure.map Prod.fst (centeredRedrawCoupling μ E) = μ := by
  rw [centeredRedrawCoupling, Measure.map_map measurable_fst (centeredRedrawPair_measurable μ E hE)]
  have he : Prod.fst ∘ centeredRedrawPair μ E = Prod.fst := rfl
  rw [he, redrawCoupling_original_map μ E hpos]

theorem centeredRedrawCoupling_snd (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (E : Set (Coordinates d)) (hE : MeasurableSet E) (hpos : μ E ≠ 0) :
    Measure.map Prod.snd (centeredRedrawCoupling μ E) = centeredCoordinateLaw (cond μ E) := by
  rw [centeredRedrawCoupling, Measure.map_map measurable_snd (centeredRedrawPair_measurable μ E hE)]
  have he : Prod.snd ∘ centeredRedrawPair μ E = centerCoordinates (cond μ E) ∘ redrawState E := rfl
  rw [he, ← Measure.map_map (centerCoordinates_continuous (cond μ E)).measurable (measurable_redrawState E hE),
    redrawState_map μ E hE hpos]
  rfl

theorem centeredRedrawCoupling_linear_error_eq (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (E : Set (Coordinates d)) (hE : MeasurableSet E) (hpos : μ E ≠ 0)
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) (L : Coordinates d →L[ℝ] ℂ) :
    (∫ ω : Coordinates d × Coordinates d, ‖L ω.1 - L ω.2‖ ^ 2 ∂centeredRedrawCoupling μ E) =
      ∫ ω : Coordinates d × Coordinates d,
        ‖L ω.1 - (L (redrawState E ω) - ∫ x, L x ∂cond μ E)‖ ^ 2 ∂redrawCoupling μ E := by
  have hc := (memLp_cond_of_memLp μ E hpos hμ).integrable (by norm_num)
  rw [centeredRedrawCoupling, integral_map (centeredRedrawPair_measurable μ E hE).aemeasurable (by fun_prop)]
  simp only [centeredRedrawPair, linear_centerCoordinates (cond μ E) hc]

theorem centeredRedrawCoupling_product_error_eq (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (E : Set (Coordinates d)) (hE : MeasurableSet E) (hpos : μ E ≠ 0)
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) (L K : Coordinates d →L[ℝ] ℂ) :
    (∫ ω : Coordinates d × Coordinates d, ‖L ω.1 * K ω.1 - L ω.2 * K ω.2‖ ^ 2
      ∂centeredRedrawCoupling μ E) =
      ∫ ω : Coordinates d × Coordinates d,
        ‖L ω.1 * K ω.1 - (L (redrawState E ω) - ∫ x, L x ∂cond μ E) *
          (K (redrawState E ω) - ∫ x, K x ∂cond μ E)‖ ^ 2 ∂redrawCoupling μ E := by
  have hc := (memLp_cond_of_memLp μ E hpos hμ).integrable (by norm_num)
  rw [centeredRedrawCoupling, integral_map (centeredRedrawPair_measurable μ E hE).aemeasurable (by fun_prop)]
  simp only [centeredRedrawPair, linear_centerCoordinates (cond μ E) hc]

end EllipticLaw
