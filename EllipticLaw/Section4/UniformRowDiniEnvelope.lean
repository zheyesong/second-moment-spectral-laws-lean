module

public import EllipticLaw.Section4.RowLinearDini

/-! # A common vanishing Dini envelope for all normalized row linear forms -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def linearDiniEnvelope (μ : Measure ℂ) (C δ : ℝ) : ℝ :=
  2 * diniEnvelope μ (Real.sqrt δ) + 2 * C * Real.sqrt δ

theorem linearDiniEnvelope_nonneg (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {C δ : ℝ} (hC : 0 ≤ C) : 0 ≤ linearDiniEnvelope μ C δ := by
  unfold linearDiniEnvelope
  exact add_nonneg (mul_nonneg (by norm_num) (diniEnvelope_nonneg μ (Real.sqrt_nonneg δ))) (by positivity)

theorem linearDiniEnvelope_tendsto_zero (μ : Measure ℂ) (hD : HasDiniSmallBall μ)
    (C : ℝ) {δ : ℕ → ℝ} (hδ : ∀ n, δ n ∈ Set.Icc (0 : ℝ) 1)
    (hlim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n => linearDiniEnvelope μ C (δ n)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun n => Real.sqrt (δ n)) atTop (nhds 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using! Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  have hmem (n : ℕ) : Real.sqrt (δ n) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (hδ n).2⟩
  have hΨ := diniEnvelope_tendsto_zero μ hD hmem hsqrt
  simpa only [linearDiniEnvelope, mul_zero, add_zero] using
    (hΨ.const_mul 2).add (hsqrt.const_mul (2 * C))

theorem uniform_rowLinear_diniEnvelope_small (L : EntryLaw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℕ → ℝ}, (∀ n, δ n ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto δ atTop (nhds 0) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ {ι : Type} [Fintype ι] (b : ι → ℂ), (∑ j, ‖b j‖ ^ 2 = 1) →
          diniEnvelope (rowLinearLaw L.toCenteredUnitLaw b) (δ n) < ε := by
  obtain ⟨C, hC, hbound⟩ := L.normalized_linear_forms_dini
  refine ⟨C, hC, ?_⟩
  intro δ hδ hlim ε hε
  have hsmall := (linearDiniEnvelope_tendsto_zero L.law L.dini C hδ hlim).eventually (gt_mem_nhds hε)
  filter_upwards [hsmall] with n hn
  intro ι _ b hb
  exact ((hbound b hb).2 (δ n) (hδ n)).trans_lt hn

end EllipticLaw.Section4
