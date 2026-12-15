module

public import EllipticLaw.Section4.RescaledRelativeFourthBound

/-! # The integrated fourth/second moment ratio under bounded-cost rescaling -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem integrated_relative_fourth_bound (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R)
    (hThird : ∀ a d : ℕ, a + d = 3 → (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0)
    (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j)
    (r c : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i)
    {M ε : ℝ} (hM : 0 < M)
    (hrow : ∀ i, ∑ j, rescaleProfile S r c i j ≤ M)
    (hcol : ∀ j, ∑ i, rescaleProfile S r c i j ≤ M)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hentry : ∀ i j, rescaleProfile S r c i j ≤ M * ε)
    {J m : ℕ} (hJ : 0 < J) (hm : 0 < m)
    (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] :
    IntegrableOn (phaseRelativeFourthMoment L w S a) E ∧
      (∀ᵐ z ∂((volume : Measure ℂ).restrict E), 0 ≤ phaseRelativeFourthMoment L w S a z) ∧
      (∫ z in E, phaseRelativeFourthMoment L w S a z) ≤
        ((volume : Measure ℂ).restrict E).real Set.univ * Real.log 3 / (J : ℝ) +
        2 * (((volume : Measure ℂ).restrict E).real Set.univ * (rescalingCost r c + Real.log (1 + M)) + Real.pi) / m +
        ((volume : Measure ℂ).restrict E).real Set.univ * fourthCycleCoefficient (∫ u, ‖u‖ ^ 4 ∂L.law) J m * ε := by
  let ν := (volume : Measure ℂ).restrict E
  let C := fourthCycleCoefficient (∫ u, ‖u‖ ^ 4 ∂L.law) J m
  let g := fun z => Real.log 3 / (J : ℝ) + 2 * rescaledCenterLogPenalty M a r c z / m + C * ε
  have hPenalty := rescaledCenterLogPenalty_integrable_bound hM.le a r c hr hc E
  have hi₁ := (integrable_const (Real.log 3 / (J : ℝ))).add ((hPenalty.1.const_mul 2).div_const m)
  change Integrable (fun z => Real.log 3 / (J : ℝ) + 2 * rescaledCenterLogPenalty M a r c z / m) ν at hi₁
  have hig : Integrable g ν := hi₁.add (integrable_const (C * ε))
  have hAE : ∀ᵐ z ∂ν, 0 ≤ phaseRelativeFourthMoment L w S a z ∧ phaseRelativeFourthMoment L w S a z ≤ g z :=
    ae_restrict_of_ae (phaseRelativeFourthMoment_rescaled_ae_bound L hR hThird w S a hS r c
      Fintype.card_pos hM hrow hcol hε hε1 hentry hJ hm)
  have hi : Integrable (phaseRelativeFourthMoment L w S a) ν :=
    hig.mono_nonneg (phaseRelativeFourthMoment_measurable L w S a).aestronglyMeasurable
      (hAE.mono (fun _ hz => hz.1)) (hAE.mono (fun _ hz => hz.2))
  refine ⟨hi, hAE.mono (fun _ hz => hz.1), ?_⟩
  have hh := integral_mono_ae hi hig (hAE.mono (fun _ hz => hz.2))
  change (∫ z in E, phaseRelativeFourthMoment L w S a z) ≤
    ∫ z in E, (Real.log 3 / (J : ℝ) + 2 * rescaledCenterLogPenalty M a r c z / m + C * ε) at hh
  rw [integral_add hi₁ (integrable_const _),
    integral_add (integrable_const _) ((hPenalty.1.const_mul 2).div_const m),
    integral_const, integral_const, integral_div, integral_const_mul] at hh
  simp only [smul_eq_mul] at hh
  have hmr : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPenalty.2 (by norm_num : (0 : ℝ) ≤ 2)) hmr
  calc
    _ ≤ ν.real Set.univ * (Real.log 3 / (J : ℝ)) + 2 * (∫ z in E, rescaledCenterLogPenalty M a r c z) / m +
        ν.real Set.univ * (C * ε) := hh
    _ ≤ ν.real Set.univ * (Real.log 3 / (J : ℝ)) +
        2 * (ν.real Set.univ * (rescalingCost r c + Real.log (1 + M)) + Real.pi) / m +
        ν.real Set.univ * (C * ε) := add_le_add (add_le_add (le_refl _) hp) (le_refl _)
    _ = _ := by dsimp [ν, C]; ring

end EllipticLaw.Section4
