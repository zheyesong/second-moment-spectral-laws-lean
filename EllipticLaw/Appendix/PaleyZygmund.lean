module

public import EllipticLaw.Appendix.FiniteMeasureCauchySchwarz

/-! # The Paley-Zygmund estimate used in the Section 3 Jensen-gap argument -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem paley_zygmund_half {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hX0 : ∀ x, 0 ≤ X x) (hi : Integrable X μ)
    (hi2 : Integrable (fun x => X x ^ 2) μ) (hmean : 0 < ∫ x, X x ∂μ) :
    (∫ x, X x ∂μ) ^ 2 ≤ 4 * (∫ x, X x ^ 2 ∂μ) *
      μ.real {x | (∫ y, X y ∂μ) / 2 ≤ X x} := by
  let M := ∫ x, X x ∂μ
  let A : Set Ω := {x | M / 2 ≤ X x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hX
  have hAi : Integrable (A.indicator X) μ := hi.indicator hA
  have hpoint : ∀ x, X x ≤ M / 2 + A.indicator X x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      linarith
    · rw [Set.indicator_of_notMem hx]
      have hh : X x < M / 2 := lt_of_not_ge hx
      linarith
  have hlow : M / 2 ≤ ∫ x in A, X x ∂μ := by
    have hh := integral_mono hi ((integrable_const (M / 2)).add hAi) hpoint
    rw [integral_add' (integrable_const (M / 2)) hAi, integral_indicator hA] at hh
    simp only [integral_const, probReal_univ, one_smul] at hh
    dsimp only [M] at hh ⊢
    linarith
  have hCS := integral_square_le_mass_mul_square_integral (μ.restrict A) hi.restrict hi2.restrict
  have hupper : (∫ x in A, X x ^ 2 ∂μ) ≤ ∫ x, X x ^ 2 ∂μ :=
    setIntegral_le_integral hi2 (ae_of_all μ (fun x => sq_nonneg _))
  have hmass : (μ.restrict A).real Set.univ = μ.real A := by simp only [measureReal_def, Measure.restrict_apply_univ]
  rw [hmass] at hCS
  have hnonneg : 0 ≤ ∫ x in A, X x ∂μ := integral_nonneg hX0
  have hbound := mul_le_mul_of_nonneg_left hupper (measureReal_nonneg (μ := μ) (s := A))
  have hsq := pow_le_pow_left₀ (show 0 ≤ M / 2 by positivity) hlow 2
  change M ^ 2 ≤ 4 * (∫ x, X x ^ 2 ∂μ) * μ.real A
  nlinarith

end EllipticLaw
