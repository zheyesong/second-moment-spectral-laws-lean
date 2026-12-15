module

public import EllipticLaw.Appendix.FunctionalEntropy

/-! # Bounded positive functions and the integrability needed for entropy tensorization -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem bounded_measurable_real_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {M : ℝ} (hbound : ∀ x, |f x| ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable (ae_of_all μ (fun x => by simpa using hbound x))

theorem positive_range_log_bound {δ M s : ℝ} (hδ : 0 < δ) (hlo : δ ≤ s) (hhi : s ≤ M) :
    |Real.log s| ≤ |Real.log δ| + |Real.log M| := by
  have hsl : Real.log δ ≤ Real.log s := Real.log_le_log hδ hlo
  have hsu : Real.log s ≤ Real.log M := Real.log_le_log (hδ.trans_le hlo) hhi
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log δ), abs_nonneg (Real.log M)]
  · linarith [le_abs_self (Real.log M), abs_nonneg (Real.log δ)]

theorem positive_bounded_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {δ M : ℝ} (hδ : 0 < δ) (hlo : ∀ x, δ ≤ f x) (hhi : ∀ x, f x ≤ M) :
    Integrable f μ ∧ Integrable (fun x => Real.log (f x)) μ ∧
      Integrable (fun x => f x * Real.log (f x)) μ := by
  have hfn : ∀ x, 0 ≤ f x := fun x => (hδ.trans_le (hlo x)).le
  have hfb : ∀ x, |f x| ≤ M := fun x => by rw [abs_of_nonneg (hfn x)]; exact hhi x
  refine ⟨bounded_measurable_real_integrable μ hf hfb,
    bounded_measurable_real_integrable μ hf.log (fun x => positive_range_log_bound hδ (hlo x) (hhi x)), ?_⟩
  apply bounded_measurable_real_integrable μ (hf.mul hf.log)
  intro x
  change |f x * Real.log (f x)| ≤ M * (|Real.log δ| + |Real.log M|)
  rw [abs_mul]
  exact mul_le_mul (hfb x) (positive_range_log_bound hδ (hlo x) (hhi x))
    (abs_nonneg _) (by linarith [hhi x, hfn x])

theorem positive_bounded_integral_range {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {δ M : ℝ} (hδ : 0 < δ) (hlo : ∀ x, δ ≤ f x) (hhi : ∀ x, f x ≤ M) :
    δ ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ M := by
  have hi := (positive_bounded_integrable μ hf hδ hlo hhi).1
  constructor
  · simpa using integral_mono (integrable_const δ) hi hlo
  · simpa using integral_mono hi (integrable_const M) hhi

end EllipticLaw
