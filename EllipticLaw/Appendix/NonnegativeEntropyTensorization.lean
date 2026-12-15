module

public import EllipticLaw.Appendix.NonnegativeEntropyMarginals

/-! # Entropy tensorization for two independent probability spaces -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem entropy_tensorization_two_nonnegative {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Ω × Ξ → ℝ} (hG : Measurable G) {B : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ p, 0 ≤ G p) (hhi : ∀ p, G p ≤ B) :
    functionalEntropy (μ.prod ν) G ≤
      (∫ x, functionalEntropy ν (fun y => G (x, y)) ∂μ) +
        ∫ y, functionalEntropy μ (fun x => G (x, y)) ∂ν := by
  let r : Ω → ℝ := fun x => ∫ y, G (x, y) ∂ν
  let c : Ξ → ℝ := fun y => ∫ x, G (x, y) ∂μ
  have hgl := (nonnegative_bounded_integrable (μ.prod ν) hG hB hlo hhi).2
  have hr : Measurable r := hG.stronglyMeasurable.integral_prod_right'.measurable
  have hc : Measurable c := hG.stronglyMeasurable.integral_prod_left'.measurable
  have hrange : ∀ x, 0 ≤ r x ∧ r x ≤ B := by
    intro x
    have hi := (nonnegative_bounded_integrable ν (hG.comp (by fun_prop)) hB
      (fun y => hlo (x, y)) (fun y => hhi (x, y))).1
    refine ⟨integral_nonneg (fun y => hlo (x, y)), ?_⟩
    simpa using integral_mono hi (integrable_const B) (fun y => hhi (x, y))
  have hcrange : ∀ y, 0 ≤ c y ∧ c y ≤ B := by
    intro y
    have hi := (nonnegative_bounded_integrable μ (hG.comp (by fun_prop)) hB
      (fun x => hlo (x, y)) (fun x => hhi (x, y))).1
    refine ⟨integral_nonneg (fun x => hlo (x, y)), ?_⟩
    simpa using integral_mono hi (integrable_const B) (fun x => hhi (x, y))
  have hrl := (nonnegative_bounded_integrable μ hr hB (fun x => (hrange x).1) (fun x => (hrange x).2)).2
  have hcl := (nonnegative_bounded_integrable ν hc hB (fun y => (hcrange y).1) (fun y => (hcrange y).2)).2
  have h1 : (∫ x, functionalEntropy ν (fun y => G (x, y)) ∂μ) =
      (∫ p, G p * Real.log (G p) ∂μ.prod ν) - ∫ x, r x * Real.log (r x) ∂μ := by
    change (∫ x, (∫ y, G (x, y) * Real.log (G (x, y)) ∂ν) - r x * Real.log (r x) ∂μ) = _
    rw [integral_sub hgl.integral_prod_left hrl, ← integral_prod _ hgl]
  have h2 : (∫ y, functionalEntropy μ (fun x => G (x, y)) ∂ν) =
      (∫ p, G p * Real.log (G p) ∂μ.prod ν) - ∫ y, c y * Real.log (c y) ∂ν := by
    change (∫ y, (∫ x, G (x, y) * Real.log (G (x, y)) ∂μ) - c y * Real.log (c y) ∂ν) = _
    rw [integral_sub hgl.integral_prod_right hcl, ← integral_prod_symm _ hgl]
  have hh := nonnegative_entropy_two_marginals μ ν hG hB hlo hhi
  rw [h1, h2]
  unfold functionalEntropy
  change (∫ p, G p * Real.log (G p) ∂μ.prod ν) +
      (∫ p, G p ∂μ.prod ν) * Real.log (∫ p, G p ∂μ.prod ν) ≥
      (∫ x, r x * Real.log (r x) ∂μ) + (∫ y, c y * Real.log (c y) ∂ν) at hh
  linarith

end EllipticLaw
