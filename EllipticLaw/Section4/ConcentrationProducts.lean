module

public import EllipticLaw.Section4.EntryLaw
public import EllipticLaw.Appendix.FiberMeasureBounds

/-! # Concentration bounds under independent perturbations -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem measure_le_ofReal_concentration (μ : Measure ℂ) [IsProbabilityMeasure μ] (t : ℝ) (w : ℂ) :
    μ {z | ‖z - w‖ ≤ t} ≤ ENNReal.ofReal (concentrationFunction μ t) := by
  have hh := ENNReal.ofReal_le_ofReal (probability_le_concentrationFunction μ t w)
  rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh

theorem complex_difference_concentration (μ : Measure ℂ) [IsProbabilityMeasure μ] (t : ℝ) :
    (μ.prod μ).real {p : ℂ × ℂ | ‖p.1 - p.2‖ ≤ t} ≤ concentrationFunction μ t := by
  let E := {p : ℂ × ℂ | ‖p.1 - p.2‖ ≤ t}
  have hE : MeasurableSet E := by unfold E; measurability
  have hsec (z : ℂ) (_ : z ∈ Set.univ) :
      μ (Prod.mk z ⁻¹' E) ≤ ENNReal.ofReal (concentrationFunction μ t) := by
    have he : Prod.mk z ⁻¹' E = {w : ℂ | ‖w - z‖ ≤ t} := by
      ext w
      simp only [E, Set.mem_preimage, Set.mem_setOf_eq, norm_sub_rev]
    rw [he]
    exact measure_le_ofReal_concentration μ t z
  have hh := product_fiber_measure_bound μ μ hE MeasurableSet.univ
    (show E ⊆ Set.univ ×ˢ Set.univ by intro p _; exact ⟨Set.mem_univ _, Set.mem_univ _⟩) hsec
  simp only [measure_univ, one_mul] at hh
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  simpa only [← Measure.real_def, ENNReal.toReal_ofReal (concentrationFunction_nonneg μ t)] using hr

end EllipticLaw.Section4
