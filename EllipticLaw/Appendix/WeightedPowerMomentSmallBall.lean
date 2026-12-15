module

public import EllipticLaw.Appendix.WeightedPowerConcentration
public import EllipticLaw.Appendix.WeightedRealMomentSmallBall
public import EllipticLaw.Appendix.UniformCharacteristicGap

/-! # Weighted projection concentration from one-block density and moment estimates -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem weighted_powerSmallBall_of_block_bounds {C M α : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hα : 0 < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ),
      (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, Integrable (fun ω => X i ω^2) μ) →
      (∀ i, (∫ ω, X i ω^2 ∂μ) ≤ M) →
      (∀ i a, HasPowerSmallBall μ (fun ω => (X i ω : ℂ)-a) C α) →
      ∀ w : ι → ℝ, (∑ i, (w i)^2 = 1) → ∀ a : ℂ,
        HasPowerSmallBall μ (fun ω => ((∑ i, w i*X i ω : ℝ) : ℂ)-a) A (α/(1+α)) := by
  obtain ⟨c,T,hc,hT,hgap⟩ := uniform_characteristic_gap_of_smallBall_secondMoment
    hC hα hM
  obtain ⟨A,hA,hbound⟩ := weighted_power_concentration_from_characteristics hC hc hT hα
  refine ⟨A,hA,?_⟩
  intro ι Ω _ _ μ _ X hX hi hXi hXm hSB w hw a s hs hs1
  have hg : ∀ i t, |t| ≤ T → ‖charFun (μ.map (X i)) t‖ ≤ Real.exp (-c*t^2) := by
    intro i t ht
    haveI : IsProbabilityMeasure (μ.map (X i)) :=
      (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
    apply hgap (μ.map (X i))
    · exact (integrable_map_measure (by fun_prop) (hX i).aemeasurable).mpr (hXi i)
    · rw [integral_map (hX i).aemeasurable (by fun_prop)]
      exact hXm i
    · intro z
      exact (powerSmallBall_map_iff (hX i) (by fun_prop)).mpr (hSB i z)
    · exact ht
  have hh := hbound μ X hX hi w hw hSB hg a.re s hs hs1
  have hsub : {ω | ‖((∑ i, w i*X i ω : ℝ) : ℂ)-a‖ ≤ s} ⊆
      {ω | |(∑ i, w i*X i ω)-a.re| ≤ s} := by
    intro ω hω
    have hp := Complex.abs_re_le_norm (((∑ i, w i*X i ω : ℝ) : ℂ)-a)
    simp only [Complex.sub_re,Complex.ofReal_re] at hp
    exact hp.trans hω
  rw [← ofReal_measureReal (μ := μ) (s := {ω | ‖((∑ i, w i*X i ω : ℝ) : ℂ)-a‖ ≤ s})]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans hh)

end EllipticLaw
