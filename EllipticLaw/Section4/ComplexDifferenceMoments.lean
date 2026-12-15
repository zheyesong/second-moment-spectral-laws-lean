module

public import EllipticLaw.Section4.ConcentrationProducts
public import EllipticLaw.Appendix.RealDifferenceMoments
public import EllipticLaw.Appendix.UniformCharacteristicGap
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # A coarse symmetrized second moment sufficient for the Dini linear-form bound -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem CenteredUnitLaw.difference_secondMoment_bound (L : CenteredUnitLaw) :
    Integrable (fun p : ℂ × ℂ => ‖p.1 - p.2‖ ^ 2) (L.law.prod L.law) ∧
      (∫ p : ℂ × ℂ, ‖p.1 - p.2‖ ^ 2 ∂(L.law.prod L.law)) ≤ 4 := by
  have hi₁ := L.square_integrable.comp_fst L.law
  have hi₂ := L.square_integrable.comp_snd L.law
  have hM := (hi₁.const_mul 2).add (hi₂.const_mul 2)
  have hp (p : ℂ × ℂ) : ‖p.1 - p.2‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
    have ht := norm_sub_le p.1 p.2
    nlinarith [norm_nonneg (p.1 - p.2), norm_nonneg p.1, norm_nonneg p.2, sq_nonneg (‖p.1‖ - ‖p.2‖)]
  have hi : Integrable (fun p : ℂ × ℂ => ‖p.1 - p.2‖ ^ 2) (L.law.prod L.law) := by
    apply hM.mono' (by fun_prop)
    filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hp p
  refine ⟨hi, ?_⟩
  have hh := integral_mono hi hM hp
  change (∫ p : ℂ × ℂ, ‖p.1 - p.2‖ ^ 2 ∂(L.law.prod L.law)) ≤
    ∫ p : ℂ × ℂ, 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 ∂(L.law.prod L.law) at hh
  rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2), integral_const_mul, integral_const_mul] at hh
  have h₁ : (∫ p : ℂ × ℂ, ‖p.1‖ ^ 2 ∂(L.law.prod L.law)) = 1 := by
    rw [integral_comp_measurePreserving measurePreserving_fst L.square_integrable.aestronglyMeasurable]
    exact L.variance
  have h₂ : (∫ p : ℂ × ℂ, ‖p.2‖ ^ 2 ∂(L.law.prod L.law)) = 1 := by
    rw [integral_comp_measurePreserving measurePreserving_snd L.square_integrable.aestronglyMeasurable]
    exact L.variance
  rw [h₁, h₂] at hh
  norm_num at hh ⊢
  exact hh

theorem CenteredUnitLaw.difference_tail_four (L : CenteredUnitLaw) :
    (L.law.prod L.law).real {p : ℂ × ℂ | 4 < ‖p.1 - p.2‖} ≤ 1 / 4 := by
  let F := fun p : ℂ × ℂ => ‖p.1 - p.2‖
  have hF : Measurable F := by unfold F; fun_prop
  let ν := (L.law.prod L.law).map F
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hi : Integrable (fun y : ℝ => y ^ 2) ν :=
    (integrable_map_measure (by fun_prop) hF.aemeasurable).mpr L.difference_secondMoment_bound.1
  have hm : (∫ y : ℝ, y ^ 2 ∂ν) ≤ 4 := by
    rw [integral_map hF.aemeasurable (by fun_prop)]
    exact L.difference_secondMoment_bound.2
  have hh := scalar_abs_tail_secondMoment_bound ν hi (by norm_num : (0 : ℝ) < 4)
  rw [map_measureReal_apply hF (by measurability)] at hh
  have he : F ⁻¹' {y : ℝ | 4 < |y|} = {p : ℂ × ℂ | 4 < ‖p.1 - p.2‖} := by
    ext p
    simp only [F, Set.mem_preimage, Set.mem_setOf_eq, abs_of_nonneg (norm_nonneg _)]
  rw [he] at hh
  norm_num at hh
  linarith

end EllipticLaw.Section4
