module

public import EllipticLaw.Section4.WeakTruncatedPotentials

/-! # A common positive logarithmic-tail condition for varying laws -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def UniformLogarithmicTails (μ : ℕ → Measure ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ r : ℝ, 1 ≤ r ∧ ∀ᶠ n in atTop, (∫ w, logarithmicTailKernel r w ∂μ n) < η

theorem logarithmic_tail_integral_antitone (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    (∫ w, logarithmicTailKernel s w ∂ν) ≤ ∫ w, logarithmicTailKernel r w ∂ν :=
  integral_mono (logarithmicTailKernel_integrable ν hLog (hr.trans hrs))
    (logarithmicTailKernel_integrable ν hLog hr)
    (logarithmicTailKernel_antitone (by linarith : 0 < r) hrs)

theorem uniformLogarithmicTails_const (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    UniformLogarithmicTails (fun _ => ν) := by
  intro η hη
  obtain ⟨k, hk⟩ := ((logarithmic_tail_nat_tendsto_zero ν hLog).eventually (eventually_lt_nhds hη)).exists
  exact ⟨(k + 1 : ℝ), by linarith [Nat.cast_nonneg (α := ℝ) k], Eventually.of_forall (fun _ => hk)⟩

theorem uniformLogarithmicTails_common_radius (μ : ℕ → Measure ℂ) (ν : Measure ℂ)
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (hTail : UniformLogarithmicTails μ) (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 1 ≤ r ∧ T ≤ r ∧ (∫ w, logarithmicTailKernel r w ∂ν) < η ∧
      ∀ᶠ n in atTop, (∫ w, logarithmicTailKernel r w ∂μ n) < η := by
  obtain ⟨r₁, hr₁, h₁⟩ := hTail η hη
  obtain ⟨r₂, hr₂, h₂⟩ := uniformLogarithmicTails_const ν hLogν η hη
  obtain ⟨k, hk⟩ := h₂.exists
  let r := max r₁ (max r₂ T)
  have hr₁r : r₁ ≤ r := le_max_left _ _
  have hr₂r : r₂ ≤ r := (le_max_left r₂ T).trans (le_max_right _ _)
  have hTr : T ≤ r := (le_max_right r₂ T).trans (le_max_right _ _)
  refine ⟨r, hr₁.trans hr₁r, hTr, ?_, ?_⟩
  · exact (logarithmic_tail_integral_antitone ν hLogν hr₂ hr₂r).trans_lt hk
  · filter_upwards [h₁] with n hn
    exact (logarithmic_tail_integral_antitone (μ n) (hLogμ n) hr₁ hr₁r).trans_lt hn

end EllipticLaw.Section4
