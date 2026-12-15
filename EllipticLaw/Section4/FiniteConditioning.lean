module

public import EllipticLaw.Section4.FiniteLawMaps

/-! # Actual conditional laws on finite spaces, including null events -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

def FiniteLaw.eventWeight (P : FiniteLaw α) (f : α → β) (b : β) (a : α) : ℝ :=
  if f a = b then P.mass a else 0

theorem FiniteLaw.eventWeight_nonneg (P : FiniteLaw α) (f : α → β) (b : β) :
    ∀ a, 0 ≤ P.eventWeight f b a := by
  intro a
  dsimp [FiniteLaw.eventWeight]
  split_ifs
  · exact P.nonneg a
  · exact le_rfl

theorem FiniteLaw.eventWeight_total (P : FiniteLaw α) (f : α → β) (b : β) :
    weightTotal (P.eventWeight f b) = (P.map f).mass b := rfl

/-- A null conditioning event uses the original law as a harmless fallback. -/
def FiniteLaw.condition (P : FiniteLaw α) (f : α → β) (b : β) : FiniteLaw α :=
  if h : 0 < (P.map f).mass b then
    normalizedWeightLaw (P.eventWeight f b) (P.eventWeight_nonneg f b)
      (by rwa [FiniteLaw.eventWeight_total])
  else P

theorem FiniteLaw.condition_mass_of_pos (P : FiniteLaw α) (f : α → β) (b : β)
    (hb : 0 < (P.map f).mass b) (a : α) :
    (P.condition f b).mass a = (if f a = b then P.mass a else 0) / (P.map f).mass b := by
  simp only [FiniteLaw.condition, dif_pos hb, normalizedWeightLaw,
    FiniteLaw.eventWeight_total, FiniteLaw.eventWeight]

theorem FiniteLaw.condition_of_zero (P : FiniteLaw α) (f : α → β) (b : β)
    (hb : (P.map f).mass b = 0) : P.condition f b = P := by
  simp only [FiniteLaw.condition, hb, lt_self_iff_false, dif_neg, not_false_eq_true]

theorem FiniteLaw.condition_mass_recover (P : FiniteLaw α) (f : α → β) (b : β) (a : α) :
    (P.map f).mass b * (P.condition f b).mass a = if f a = b then P.mass a else 0 := by
  by_cases hb : (P.map f).mass b = 0
  · rw [hb, zero_mul]
    by_cases hab : f a = b
    · rw [if_pos hab, P.mass_eq_zero_of_map_mass_eq_zero f hb hab]
    · rw [if_neg hab]
  · have hp : 0 < (P.map f).mass b := lt_of_le_of_ne ((P.map f).nonneg b) (Ne.symm hb)
    rw [P.condition_mass_of_pos f b hp]
    exact mul_div_cancel₀ _ hb

theorem FiniteLaw.conditional_expect (P : FiniteLaw α) (f : α → β) (g : α → ℝ) :
    (∑ b, (P.map f).mass b * ∑ a, (P.condition f b).mass a * g a) =
      ∑ a, P.mass a * g a := by
  simp only [Finset.mul_sum, ← mul_assoc, FiniteLaw.condition_mass_recover]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

def FiniteLaw.conditionalEntropy (P : FiniteLaw α) (f : α → β) : ℝ :=
  ∑ b, (P.map f).mass b * (P.condition f b).entropy

theorem FiniteLaw.conditionalEntropy_nonneg (P : FiniteLaw α) (f : α → β) :
    0 ≤ P.conditionalEntropy f :=
  Finset.sum_nonneg (fun b _ => mul_nonneg ((P.map f).nonneg b) ((P.condition f b).entropy_nonneg))

theorem FiniteLaw.condition_log_term (P : FiniteLaw α) (f : α → β) (b : β) (a : α) :
    (P.map f).mass b * ((P.condition f b).mass a * Real.log ((P.condition f b).mass a)) =
      if f a = b then P.mass a * Real.log (P.mass a / (P.map f).mass b) else 0 := by
  by_cases hb : (P.map f).mass b = 0
  · simp only [hb, zero_mul, div_zero, Real.log_zero, mul_zero, ite_self]
  · have hp : 0 < (P.map f).mass b := lt_of_le_of_ne ((P.map f).nonneg b) (Ne.symm hb)
    rw [P.condition_mass_of_pos f b hp]
    by_cases hab : f a = b
    · simp only [if_pos hab]
      rw [← mul_assoc, mul_div_cancel₀ _ hb]
    · simp only [if_neg hab, zero_div, zero_mul, mul_zero]

theorem FiniteLaw.conditionalEntropy_logRatio (P : FiniteLaw α) (f : α → β) :
    P.conditionalEntropy f = -∑ a, P.mass a * Real.log (P.mass a / (P.map f).mass (f a)) := by
  simp only [FiniteLaw.conditionalEntropy, FiniteLaw.entropy, mul_neg, Finset.mul_sum,
    FiniteLaw.condition_log_term, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem FiniteLaw.mass_mul_log_conditional (P : FiniteLaw α) (f : α → β) (a : α) :
    P.mass a * Real.log (P.mass a / (P.map f).mass (f a)) =
      P.mass a * Real.log (P.mass a) - P.mass a * Real.log ((P.map f).mass (f a)) := by
  by_cases hp : P.mass a = 0
  · simp only [hp, zero_mul, sub_self]
  · have hb : (P.map f).mass (f a) ≠ 0 :=
      (P.map_mass_pos f (lt_of_le_of_ne (P.nonneg a) (Ne.symm hp))).ne'
    rw [Real.log_div hp hb]
    ring

theorem FiniteLaw.entropy_chain_rule (P : FiniteLaw α) (f : α → β) :
    P.entropy = (P.map f).entropy + P.conditionalEntropy f := by
  have hh := P.map_expect f (fun b => Real.log ((P.map f).mass b))
  rw [P.conditionalEntropy_logRatio f]
  simp_rw [P.mass_mul_log_conditional f]
  rw [Finset.sum_sub_distrib, ← hh]
  simp only [FiniteLaw.entropy]
  ring

theorem FiniteLaw.entropy_map_le (P : FiniteLaw α) (f : α → β) :
    (P.map f).entropy ≤ P.entropy := by
  have hh := P.entropy_chain_rule f
  have hn := P.conditionalEntropy_nonneg f
  linarith

end EllipticLaw.Section4
