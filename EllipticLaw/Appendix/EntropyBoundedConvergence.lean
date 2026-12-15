module

public import EllipticLaw.Appendix.PositiveBoundedIntegrals

/-! # Bounded convergence of entropy, including zero values -/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem nonnegative_mul_log_abs_bound {s : ℝ} (hs : 0 ≤ s) :
    |s * Real.log s| ≤ 1 + s ^ 2 := by
  have hlo := entropyGap_nonneg hs (show (0 : ℝ) < 1 by norm_num)
  have hhi := entropyGap_quadratic_upper hs (show (0 : ℝ) < 1 by norm_num)
  simp only [entropyGap, div_one] at hlo hhi
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem nonnegative_bounded_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ B) :
    Integrable f μ ∧ Integrable (fun x => f x * Real.log (f x)) μ := by
  refine ⟨bounded_measurable_real_integrable μ hf (fun x => by rw [abs_of_nonneg (hlo x)]; exact hhi x), ?_⟩
  apply bounded_measurable_real_integrable μ (hf.mul hf.log)
  intro x
  change |f x * Real.log (f x)| ≤ 1 + B ^ 2
  exact (nonnegative_mul_log_abs_bound (hlo x)).trans (by nlinarith [hhi x, hlo x])

theorem entropy_bounded_integral_convergence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hF : ∀ n, Measurable (F n)) {B : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ n x, 0 ≤ F n x) (hhi : ∀ n x, F n x ≤ B)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (nhds (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (nhds (∫ x, f x ∂μ)) ∧
      Tendsto (fun n => ∫ x, F n x * Real.log (F n x) ∂μ) atTop
        (nhds (∫ x, f x * Real.log (f x) ∂μ)) := by
  constructor
  · apply tendsto_integral_of_dominated_convergence (fun _ => B)
    · exact fun n => (hF n).aestronglyMeasurable
    · exact integrable_const B
    · intro n
      exact ae_of_all μ (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hlo n x)]; exact hhi n x)
    · exact ae_of_all μ hlim
  · apply tendsto_integral_of_dominated_convergence (fun _ => 1 + B ^ 2)
    · exact fun n => ((hF n).mul (hF n).log).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply ae_of_all μ
      intro x
      rw [Real.norm_eq_abs]
      exact (nonnegative_mul_log_abs_bound (hlo n x)).trans (by nlinarith [hhi n x, hlo n x])
    · apply ae_of_all μ
      intro x
      exact Real.continuous_mul_log.continuousAt.tendsto.comp (hlim x)

theorem functionalEntropy_bounded_convergence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hF : ∀ n, Measurable (F n)) {B : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ n x, 0 ≤ F n x) (hhi : ∀ n x, F n x ≤ B)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (nhds (f x))) :
    Tendsto (fun n => functionalEntropy μ (F n)) atTop (nhds (functionalEntropy μ f)) := by
  obtain ⟨h1, h2⟩ := entropy_bounded_integral_convergence μ hF hB hlo hhi hlim
  exact h2.sub (Real.continuous_mul_log.continuousAt.tendsto.comp h1)

end EllipticLaw
