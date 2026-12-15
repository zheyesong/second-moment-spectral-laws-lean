module

public import EllipticLaw.Section4.PriorityNormEstimates

/-! # Weighted Cauchy--Schwarz for actual finite probability laws -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [Fintype α]

theorem FiniteLaw.mean_sqrt_product_le (P : FiniteLaw α) (f g : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) :
    (∑ a, P.mass a * (Real.sqrt (f a) * Real.sqrt (g a))) ≤
      Real.sqrt (∑ a, P.mass a * f a) * Real.sqrt (∑ a, P.mass a * g a) := by
  have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun a => Real.sqrt (P.mass a) * Real.sqrt (f a))
    (fun a => Real.sqrt (P.mass a) * Real.sqrt (g a))
  have he (a : α) : (Real.sqrt (P.mass a) * Real.sqrt (f a)) *
      (Real.sqrt (P.mass a) * Real.sqrt (g a)) = P.mass a *
        (Real.sqrt (f a) * Real.sqrt (g a)) := by
    calc
      _ = Real.sqrt (P.mass a) ^ 2 * (Real.sqrt (f a) * Real.sqrt (g a)) := by ring
      _ = _ := by rw [Real.sq_sqrt (P.nonneg a)]
  simpa only [he, mul_pow, Real.sq_sqrt (P.nonneg _), Real.sq_sqrt (hf _),
    Real.sq_sqrt (hg _)] using hh

theorem FiniteLaw.mean_sqrt_le (P : FiniteLaw α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a, P.mass a * Real.sqrt (f a)) ≤ Real.sqrt (∑ a, P.mass a * f a) := by
  have hh := P.mean_sqrt_product_le f (fun _ => 1) hf (fun _ => zero_le_one)
  simpa only [Real.sqrt_one, mul_one, P.total] using hh

end EllipticLaw.Section4
