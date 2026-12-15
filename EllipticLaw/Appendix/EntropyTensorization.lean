module

public import EllipticLaw.Appendix.EntropyTwoMarginals

/-! # Entropy tensorization for two independent probability spaces -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem entropy_tensorization_two {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Ω × Ξ → ℝ} (hG : Measurable G) {δ B : ℝ} (hδ : 0 < δ)
    (hlo : ∀ p, δ ≤ G p) (hhi : ∀ p, G p ≤ B) :
    functionalEntropy (μ.prod ν) G ≤
      (∫ x, functionalEntropy ν (fun y => G (x, y)) ∂μ) +
        ∫ y, functionalEntropy μ (fun x => G (x, y)) ∂ν := by
  let r : Ω → ℝ := fun x => ∫ y, G (x, y) ∂ν
  let c : Ξ → ℝ := fun y => ∫ x, G (x, y) ∂μ
  have hgl := (positive_bounded_integrable (μ.prod ν) hG hδ hlo hhi).2.2
  have hr : Measurable r := hG.stronglyMeasurable.integral_prod_right'.measurable
  have hc : Measurable c := hG.stronglyMeasurable.integral_prod_left'.measurable
  have hrange : ∀ x, δ ≤ r x ∧ r x ≤ B := fun x =>
    positive_bounded_integral_range ν (hG.comp (by fun_prop)) hδ
      (fun y => hlo (x, y)) (fun y => hhi (x, y))
  have hcrange : ∀ y, δ ≤ c y ∧ c y ≤ B := fun y =>
    positive_bounded_integral_range μ (hG.comp (by fun_prop)) hδ
      (fun x => hlo (x, y)) (fun x => hhi (x, y))
  have hrl := (positive_bounded_integrable μ hr hδ (fun x => (hrange x).1) (fun x => (hrange x).2)).2.2
  have hcl := (positive_bounded_integrable ν hc hδ (fun y => (hcrange y).1) (fun y => (hcrange y).2)).2.2
  have h1 : (∫ x, functionalEntropy ν (fun y => G (x, y)) ∂μ) =
      (∫ p, G p * Real.log (G p) ∂μ.prod ν) - ∫ x, r x * Real.log (r x) ∂μ := by
    change (∫ x, (∫ y, G (x, y) * Real.log (G (x, y)) ∂ν) - r x * Real.log (r x) ∂μ) = _
    rw [integral_sub hgl.integral_prod_left hrl, ← integral_prod _ hgl]
  have h2 : (∫ y, functionalEntropy μ (fun x => G (x, y)) ∂ν) =
      (∫ p, G p * Real.log (G p) ∂μ.prod ν) - ∫ y, c y * Real.log (c y) ∂ν := by
    change (∫ y, (∫ x, G (x, y) * Real.log (G (x, y)) ∂μ) - c y * Real.log (c y) ∂ν) = _
    rw [integral_sub hgl.integral_prod_right hcl, ← integral_prod_symm _ hgl]
  have hh := entropy_two_marginals μ ν hG hδ hlo hhi
  rw [h1, h2]
  unfold functionalEntropy
  change (∫ p, G p * Real.log (G p) ∂μ.prod ν) +
      (∫ p, G p ∂μ.prod ν) * Real.log (∫ p, G p ∂μ.prod ν) ≥
      (∫ x, r x * Real.log (r x) ∂μ) + (∫ y, c y * Real.log (c y) ∂ν) at hh
  linarith

end EllipticLaw
