module

public import EllipticLaw.Section4.FiniteRelativeEntropy
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Logarithmic Jensen inequalities for finite and continuous probability averages -/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [Fintype α]

theorem FiniteLaw.mean_log_le_log_mean (P : FiniteLaw α) (x : α → ℝ)
    (hx : ∀ a, P.mass a ≠ 0 → 0 < x a) :
    (∑ a, P.mass a * Real.log (x a)) ≤ Real.log (∑ a, P.mass a * x a) := by
  let W : α → ℝ := fun a => P.mass a * x a
  have hW : ∀ a, 0 ≤ W a := by
    intro a
    by_cases ha : P.mass a = 0
    · simp only [W, ha, zero_mul, le_refl]
    · exact mul_nonneg (P.nonneg a) (hx a ha).le
  obtain ⟨a₀, ha₀⟩ := P.exists_mass_pos
  have hZ : 0 < weightTotal W :=
    (mul_pos ha₀ (hx a₀ ha₀.ne')).trans_le
      (Finset.single_le_sum (s := Finset.univ) (fun a _ => hW a) (Finset.mem_univ a₀))
  have hs : ∀ a, W a = 0 → P.mass a = 0 := by
    intro a hw
    by_contra ha
    exact (mul_pos (lt_of_le_of_ne (P.nonneg a) (Ne.symm ha)) (hx a ha)).ne' hw
  have hh := P.entropy_le_log_weightTotal W hW hZ hs
  have ht (a : α) : P.mass a * Real.log (W a) =
      P.mass a * Real.log (P.mass a) + P.mass a * Real.log (x a) := by
    by_cases ha : P.mass a = 0
    · simp only [ha, zero_mul, zero_add]
    · change P.mass a * Real.log (P.mass a * x a) = _
      rw [Real.log_mul ha (hx a ha).ne']
      ring
  simp_rw [ht] at hh
  rw [Finset.sum_add_distrib] at hh
  change -(∑ a, P.mass a * Real.log (P.mass a)) ≤
    Real.log (∑ a, P.mass a * x a) -
      ((∑ a, P.mass a * Real.log (P.mass a)) + ∑ a, P.mass a * Real.log (x a)) at hh
  linarith

theorem integral_log_jensen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (hlog : Integrable (fun x => Real.log (f x)) μ)
    (hpos : ∀ᵐ x ∂μ, 0 < f x) :
    0 < (∫ x, f x ∂μ) ∧ (∫ x, Real.log (f x) ∂μ) ≤ Real.log (∫ x, f x ∂μ) := by
  have he : (fun x => Real.exp (Real.log (f x))) =ᵐ[μ] f := hpos.mono (fun x hx => Real.exp_log hx)
  have hi : Integrable (fun x => Real.exp (Real.log (f x))) μ := hf.congr he.symm
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all μ (fun x => Set.mem_univ (Real.log (f x)))) hlog hi
  rw [integral_congr_ae he] at hj
  have hmean := (Real.exp_pos (∫ x, Real.log (f x) ∂μ)).trans_le hj
  have hh := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp] at hh
  exact ⟨hmean, hh⟩

theorem mixed_log_jensen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : FiniteLaw α) (f : α → Ω → ℝ)
    (hf : ∀ a, P.mass a ≠ 0 → Integrable (f a) μ)
    (hlog : ∀ a, P.mass a ≠ 0 → Integrable (fun x => Real.log (f a x)) μ)
    (hpos : ∀ a, P.mass a ≠ 0 → ∀ᵐ x ∂μ, 0 < f a x) :
    (∑ a, P.mass a * ∫ x, Real.log (f a x) ∂μ) ≤ Real.log (∑ a, P.mass a * ∫ x, f a x ∂μ) := by
  have hh (a : α) (ha : P.mass a ≠ 0) := integral_log_jensen μ (f a) (hf a ha) (hlog a ha) (hpos a ha)
  calc
    _ ≤ ∑ a, P.mass a * Real.log (∫ x, f a x ∂μ) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : P.mass a = 0
      · simp only [ha, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (hh a ha).2 (P.nonneg a)
    _ ≤ _ := P.mean_log_le_log_mean _ (fun a ha => (hh a ha).1)

end EllipticLaw.Section4
