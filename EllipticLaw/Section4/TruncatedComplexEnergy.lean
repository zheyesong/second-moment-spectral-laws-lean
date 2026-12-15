module

public import EllipticLaw.Section4.ComplexDifferenceMoments
public import EllipticLaw.Section4.SymmetrizedCharacteristic

/-! # A uniformly positive truncated symmetrized energy -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def complexDifferenceWindow : Set (ℂ × ℂ) := {p | ‖p.1 - p.2‖ ≤ 4}

theorem complexDifferenceWindow_measurable : MeasurableSet complexDifferenceWindow := by
  unfold complexDifferenceWindow
  measurability

def truncatedComplexDifferenceEnergy (μ : Measure ℂ) : ℝ :=
  ∫ p in complexDifferenceWindow, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ)

theorem truncatedComplexDifferenceEnergy_nonneg (μ : Measure ℂ) :
    0 ≤ truncatedComplexDifferenceEnergy μ := integral_nonneg (fun _ => sq_nonneg _)

theorem CenteredUnitLaw.truncatedComplexDifferenceEnergy_lower (L : CenteredUnitLaw)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hQ : concentrationFunction L.law r₀ ≤ 1 / 2) :
    r₀ ^ 2 / 4 ≤ truncatedComplexDifferenceEnergy L.law := by
  let A : Set (ℂ × ℂ) := {p | ‖p.1 - p.2‖ ≤ r₀}
  let B : Set (ℂ × ℂ) := {p | 4 < ‖p.1 - p.2‖}
  let E := (A ∪ B)ᶜ
  have hA : MeasurableSet A := by unfold A; measurability
  have hB : MeasurableSet B := by unfold B; measurability
  have hE : MeasurableSet E := (hA.union hB).compl
  have hmA : (L.law.prod L.law).real A ≤ 1 / 2 :=
    (complex_difference_concentration L.law r₀).trans hQ
  have hmB : (L.law.prod L.law).real B ≤ 1 / 4 := L.difference_tail_four
  have hmE : 1 / 4 ≤ (L.law.prod L.law).real E := by
    dsimp only [E]
    rw [measureReal_compl (hA.union hB), probReal_univ]
    have hh := measureReal_union_le (μ := L.law.prod L.law) A B
    linarith
  have hsub : E ⊆ complexDifferenceWindow := by
    intro p hp
    have hh : ¬ (‖p.1 - p.2‖ ≤ r₀ ∨ 4 < ‖p.1 - p.2‖) := hp
    exact le_of_not_gt (fun h => hh (Or.inr h))
  have hi := L.difference_secondMoment_bound.1
  have hlow : r₀ ^ 2 * (L.law.prod L.law).real E ≤
      ∫ p in E, ‖p.1 - p.2‖ ^ 2 ∂(L.law.prod L.law) := by
    apply setIntegral_ge_of_const_le_real hE (measure_ne_top _ _) _ hi.integrableOn
    intro p hp
    have hh : ¬ (‖p.1 - p.2‖ ≤ r₀ ∨ 4 < ‖p.1 - p.2‖) := hp
    have hn : r₀ < ‖p.1 - p.2‖ := lt_of_not_ge (fun h => hh (Or.inl h))
    nlinarith [norm_nonneg (p.1 - p.2)]
  have hmono := setIntegral_mono_set (μ := L.law.prod L.law) hi.integrableOn
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub)
  have hmul := mul_le_mul_of_nonneg_left hmE (sq_nonneg r₀)
  change _ ≤ truncatedComplexDifferenceEnergy L.law at hmono
  linarith

end EllipticLaw.Section4
