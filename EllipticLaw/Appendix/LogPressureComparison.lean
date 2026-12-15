module

public import EllipticLaw.Appendix.ExpectedJensenComparison
public import EllipticLaw.Section3

/-! # Proposition 3.5: the comparison (3.10) in the paper's moment notation -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exp_log_norm_moments_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} (hne : ∀ᵐ x ∂μ, f x ≠ 0) (k : ℕ) :
    (fun x => Real.exp ((k : ℝ) * Real.log ‖f x‖)) =ᵐ[μ] (fun x => ‖f x‖ ^ k) := by
  filter_upwards [hne] with x hx
  rw [Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hx)]

theorem log_pressure_comparison_of_concentration (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℂ),
      Measurable f → (∀ᵐ x ∂μ, f x ≠ 0) → Integrable (fun x => Real.log ‖f x‖) μ →
      Integrable (fun x => ‖f x‖ ^ 2) μ → Integrable (fun x => ‖f x‖ ^ 4) μ →
      ∀ N : ℕ, 0 < N →
      (∀ s : ℝ, 0 ≤ s → μ.real {x | s ≤ Real.log ‖f x‖ - ∫ y, Real.log ‖f y‖ ∂μ} ≤
        2 * Real.exp (-c * min (s ^ 2 / N) s)) →
      Integrable (fun x => (Real.log ‖f x‖ - ∫ y, Real.log ‖f y‖ ∂μ) ^ 4) μ →
      (∫ x, (Real.log ‖f x‖ - ∫ y, Real.log ‖f y‖ ∂μ) ^ 4 ∂μ) ≤ C * (N : ℝ) ^ 2 →
      let M := ∫ x, ‖f x‖ ^ 2 ∂μ
      let F := ∫ x, ‖f x‖ ^ 4 ∂μ
      let r := momentRatio N M F
      (∫ x, |Real.log ‖f x‖ / N - pressure N M| ∂μ) ≤
        K * (Real.sqrt r + r + Real.sqrt (1 / (N : ℝ))) := by
  obtain ⟨K, hK, hb⟩ := expected_jensen_comparison_of_concentration c C hc hC
  refine ⟨K, hK, ?_⟩
  intro Ω _ μ _ f hf hne hiLog hi2 hi4 N hN htail hiCenter4 hCenter4 M F r
  let Y : Ω → ℝ := fun x => Real.log ‖f x‖
  have he2 := exp_log_norm_moments_ae hne 2
  have he4 := exp_log_norm_moments_ae hne 4
  have hiExp2 : Integrable (fun x => Real.exp (2 * Y x)) μ := hi2.congr he2.symm
  have hiExp4 : Integrable (fun x => Real.exp (4 * Y x)) μ := hi4.congr he4.symm
  have hm2 : mgf Y μ 2 = M := integral_congr_ae he2
  have hm4 : mgf Y μ 4 = F := integral_congr_ae he4
  have hM : 0 < M := hm2 ▸ mgf_pos hiExp2
  have hF : 0 < F := hm4 ▸ mgf_pos hiExp4
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hh := hb Ω μ Y hf.norm.log hiLog hiExp2 hiExp4 N hN1 htail hiCenter4 hCenter4
  have hRatio : (Real.log (mgf Y μ 4) - 2 * Real.log (mgf Y μ 2)) / N = r := by
    dsimp only [r]
    rw [hm2, hm4, momentRatio_eq hM hF]
    ring
  have hRoot : Real.sqrt (1 / (N : ℝ)) = 1 / Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hRatio, hm2, ← hRoot] at hh
  exact hh

end EllipticLaw
