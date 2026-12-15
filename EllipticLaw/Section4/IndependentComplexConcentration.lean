module

public import EllipticLaw.Section4.ConcentrationProducts
public import Mathlib.Probability.Independence.Basic

/-! # Conditioning on an independent complex summand -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem independent_complex_add_concentration {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℂ}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y μ)
    {r B : ℝ} (hSingle : ∀ a : ℂ, μ {ω | ‖X ω - a‖ ≤ r} ≤ ENNReal.ofReal B) (a : ℂ) :
    μ {ω | ‖X ω + Y ω - a‖ ≤ r} ≤ ENNReal.ofReal B := by
  let νX := μ.map X
  let νY := μ.map Y
  let E : Set (ℂ × ℂ) := {p | ‖p.2 + p.1 - a‖ ≤ r}
  have hE : MeasurableSet E := by unfold E; measurability
  have hfib : ∀ y ∈ (Set.univ : Set ℂ), νX (Prod.mk y ⁻¹' E) ≤ ENNReal.ofReal B := by
    intro y _
    rw [show νX = μ.map X from rfl, Measure.map_apply hX (hE.preimage (by fun_prop))]
    have he : X ⁻¹' (Prod.mk y ⁻¹' E) = {ω | ‖X ω - (a - y)‖ ≤ r} := by
      ext ω
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq]
      have halg : X ω + y - a = X ω - (a - y) := by ring
      rw [halg]
    rw [he]
    exact hSingle (a - y)
  have hh := product_fiber_measure_bound νY νX hE MeasurableSet.univ
    (show E ⊆ Set.univ ×ˢ Set.univ from fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩) hfib
  simp only [measure_univ, one_mul] at hh
  have hmap : μ.map (fun ω => (Y ω, X ω)) = νY.prod νX :=
    hi.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable
  rw [← hmap, Measure.map_apply (hY.prodMk hX) hE] at hh
  simpa only [E, Set.preimage_ofPred_eq] using hh

end EllipticLaw.Section4
