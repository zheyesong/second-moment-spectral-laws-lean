module

public import EllipticLaw.Section4.ConditionalVariableEntropy

/-! # Recovery of joint and marginal probabilities from finite conditional laws -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem FiniteLaw.indicator_expect [DecidableEq β] (P : FiniteLaw α) (f : α → β) (b : β) :
    (∑ a, P.mass a * (if f a = b then 1 else 0)) = (P.map f).mass b := by
  simp only [FiniteLaw.map_mass, mul_ite, mul_one, mul_zero]

theorem FiniteLaw.conditional_map_mass_mean [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) (b : β) :
    (∑ c, (P.map g).mass c * ((P.condition g c).map f).mass b) = (P.map f).mass b := by
  have hh := P.conditional_expect g (fun a => if f a = b then 1 else 0)
  simpa only [FiniteLaw.indicator_expect] using hh

theorem FiniteLaw.conditional_map_mass_recover [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) (b : β) (c : γ) :
    (P.map g).mass c * ((P.condition g c).map f).mass b =
      (P.map (fun a => (f a, g a))).mass (b, c) := by
  change (P.map g).mass c * (∑ a, if f a = b then (P.condition g c).mass a else 0) =
    ∑ a, if (f a, g a) = (b, c) then P.mass a else 0
  simp only [Finset.mul_sum, mul_ite, mul_zero, FiniteLaw.condition_mass_recover]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hf : f a = b <;> by_cases hg : g a = c <;> simp [hf, hg]

theorem FiniteLaw.bool_mass_false (P : FiniteLaw Bool) : P.mass false = 1 - P.mass true := by
  have hh := P.total
  simp only [Fintype.sum_bool] at hh
  linarith

end EllipticLaw.Section4
