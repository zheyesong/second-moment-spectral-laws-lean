module

public import EllipticLaw.Appendix.UniformL2Convergence

/-! # An integral-square formulation of uniform L2 to L1 convergence -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem eLpNorm_two_eq_sqrt_integral_square {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (h2 : Integrable (fun x => f x ^ 2) μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂μ)) := by
  have hLp := (memLp_two_iff_integrable_sq hf).mpr h2
  have hh := MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hLp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    one_div, Real.sqrt_eq_rpow] using! hh

theorem memLp_two_limit_of_integral_square_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (h2 : ∀ n, Integrable (fun x => f n x ^ 2) μ)
    (hbound : ∀ n, (∫ x, f n x ^ 2 ∂μ) ≤ C)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (nhds (g x))) : MemLp g 2 μ := by
  have hb (n : ℕ) : eLpNorm (f n) 2 μ ≤ ENNReal.ofReal (Real.sqrt C) := by
    rw [eLpNorm_two_eq_sqrt_integral_square μ (f n) (hf n) (h2 n)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hbound n))
  exact (Lp.eLpNorm_le_of_ae_tendsto (Filter.Eventually.of_forall hb) hf hg hconv).trans_lt
    ENNReal.ofReal_lt_top

theorem tendsto_L1_of_integral_square_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (h2 : ∀ n, Integrable (fun x => f n x ^ 2) μ)
    (hbound : ∀ n, (∫ x, f n x ^ 2 ∂μ) ≤ C)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (nhds (g x))) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (nhds 0) := by
  apply tendsto_L1_of_eLpNorm_two_bound μ f g hf hg (ENNReal.ofReal (Real.sqrt C)) ENNReal.ofReal_ne_top _ hconv
  intro n
  rw [eLpNorm_two_eq_sqrt_integral_square μ (f n) (hf n) (h2 n)]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hbound n))

end EllipticLaw
