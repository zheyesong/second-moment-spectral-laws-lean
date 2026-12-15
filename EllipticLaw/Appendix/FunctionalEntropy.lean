module

public import EllipticLaw.Appendix.EntropyGap

/-! # Appendix A.5: entropy and its positive-reference variational formula -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def functionalEntropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℝ) : ℝ :=
  (∫ x, g x * Real.log (g x) ∂μ) - (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ)

theorem entropyGap_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hlog : Integrable (fun x => g x * Real.log (g x)) μ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => entropyGap (g x) a) μ := by
  have he : (fun x => entropyGap (g x) a) =
      (fun x => g x * Real.log (g x) - g x * Real.log a - g x + a) :=
    funext (fun _ => entropyGap_log_identity ha)
  rw [he]
  exact ((hlog.sub (hg.mul_const (Real.log a))).sub hg).add (integrable_const a)

theorem functionalEntropy_variational_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hlog : Integrable (fun x => g x * Real.log (g x)) μ) {a : ℝ} (ha : 0 < a) :
    (∫ x, entropyGap (g x) a ∂μ) = functionalEntropy μ g + entropyGap (∫ x, g x ∂μ) a := by
  have h1 : Integrable (fun x => g x * Real.log (g x) - g x * Real.log a) μ := hlog.sub (hg.mul_const _)
  have h2 : Integrable (fun x => g x * Real.log (g x) - g x * Real.log a - g x) μ := h1.sub hg
  simp_rw [entropyGap_log_identity ha]
  rw [integral_add h2 (integrable_const a), integral_sub h1 hg,
    integral_sub hlog (hg.mul_const _), integral_mul_const]
  simp only [integral_const, probReal_univ, one_smul, functionalEntropy]
  ring

theorem functionalEntropy_le_integral_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hlog : Integrable (fun x => g x * Real.log (g x)) μ) (hgn : ∀ᵐ x ∂μ, 0 ≤ g x)
    {a : ℝ} (ha : 0 < a) : functionalEntropy μ g ≤ ∫ x, entropyGap (g x) a ∂μ := by
  rw [functionalEntropy_variational_identity μ hg hlog ha]
  exact le_add_of_nonneg_right (entropyGap_nonneg (integral_nonneg_of_ae hgn) ha)

theorem functionalEntropy_eq_integral_mean_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hlog : Integrable (fun x => g x * Real.log (g x)) μ) (hm : 0 < ∫ x, g x ∂μ) :
    functionalEntropy μ g = ∫ x, entropyGap (g x) (∫ y, g y ∂μ) ∂μ := by
  rw [functionalEntropy_variational_identity μ hg hlog hm, entropyGap_self, add_zero]

theorem functionalEntropy_zero_of_ae_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {g : Ω → ℝ} (hg : ∀ᵐ x ∂μ, g x = 0) : functionalEntropy μ g = 0 := by
  have h1 : (∫ x, g x ∂μ) = 0 := by
    rw [show (∫ x, g x ∂μ) = ∫ _ : Ω, (0 : ℝ) ∂μ from integral_congr_ae hg, integral_zero]
  have h2 : (∫ x, g x * Real.log (g x) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hg] with x hx
    simp [hx]
  simp [functionalEntropy, h1, h2]

end EllipticLaw
