module

public import EllipticLaw.Appendix.FunctionalEntropy

/-! # Appendix A.5: a probability-space entropy bound by squared oscillation -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem functionalEntropy_square_positive_range_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {a Q : ℝ} (ha : 0 < a) (_hQ : 0 ≤ Q) (hmax : ∀ᵐ x ∂μ, |f x| ≤ a)
    (hosc : ∀ᵐ x ∂μ, (|f x| - a) ^ 2 ≤ Q) :
    Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2)) μ ∧
      functionalEntropy μ (fun x => f x ^ 2) ≤ 4 * Q := by
  have hg : Integrable (fun x => f x ^ 2) μ := by
    apply (integrable_const (a ^ 2)).mono' (hf.pow_const 2).aestronglyMeasurable
    filter_upwards [hmax] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (f x), abs_nonneg (f x)]
  have hGap : Measurable (fun x => entropyGap (f x ^ 2) (a ^ 2)) := by
    unfold entropyGap
    fun_prop
  have hupper : ∀ᵐ x ∂μ, entropyGap (f x ^ 2) (a ^ 2) ≤ 4 * Q := by
    filter_upwards [hmax, hosc] with x hx hq
    exact (entropyGap_square_upper ha hx).trans (mul_le_mul_of_nonneg_left hq (by norm_num))
  have hgi : Integrable (fun x => entropyGap (f x ^ 2) (a ^ 2)) μ := by
    apply (integrable_const (4 * Q)).mono' hGap.aestronglyMeasurable
    filter_upwards [hupper] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (entropyGap_nonneg (sq_nonneg _) (sq_pos_of_pos ha))]
    exact hx
  have he : (fun x => f x ^ 2 * Real.log (f x ^ 2)) =
      (fun x => entropyGap (f x ^ 2) (a ^ 2) + (f x ^ 2) * Real.log (a ^ 2) + f x ^ 2 - a ^ 2) := by
    funext x
    rw [entropyGap_log_identity (sq_pos_of_pos ha)]
    ring
  have hl : Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2)) μ := by
    rw [he]
    exact ((hgi.add (hg.mul_const _)).add hg).sub (integrable_const _)
  refine ⟨hl, ?_⟩
  calc
    _ ≤ ∫ x, entropyGap (f x ^ 2) (a ^ 2) ∂μ :=
      functionalEntropy_le_integral_gap μ hg hl (ae_of_all μ (fun _ => sq_nonneg _)) (sq_pos_of_pos ha)
    _ ≤ ∫ _ : Ω, (4 * Q : ℝ) ∂μ := integral_mono_ae hgi (integrable_const _) hupper
    _ = _ := by simp

theorem functionalEntropy_square_range_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {a Q : ℝ} (ha : 0 ≤ a) (hQ : 0 ≤ Q) (hmax : ∀ᵐ x ∂μ, |f x| ≤ a)
    (hosc : ∀ᵐ x ∂μ, (|f x| - a) ^ 2 ≤ Q) :
    Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2)) μ ∧
      functionalEntropy μ (fun x => f x ^ 2) ≤ 4 * Q := by
  rcases ha.eq_or_lt with ha | ha
  · have hz : ∀ᵐ x ∂μ, f x ^ 2 = 0 := by
      filter_upwards [hmax] with x hx
      rw [← ha] at hx
      have hh : f x = 0 := abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))
      simp [hh]
    have hl : (fun x => f x ^ 2 * Real.log (f x ^ 2)) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hz] with x hx
      simp [hx]
    refine ⟨(integrable_congr hl).mpr (integrable_zero _ _ _), ?_⟩
    rw [functionalEntropy_zero_of_ae_zero μ hz]
    positivity
  · exact functionalEntropy_square_positive_range_bound μ hf ha hQ hmax hosc

end EllipticLaw
