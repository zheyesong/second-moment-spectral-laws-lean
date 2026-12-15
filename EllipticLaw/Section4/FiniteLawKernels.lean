module

public import EllipticLaw.Section4.ConditionalLawMaps

/-! # Finite probability kernels and their joint laws -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β : Type*} [Fintype α] [Fintype β]

def FiniteLaw.compProd (P : FiniteLaw α) (K : α → FiniteLaw β) : FiniteLaw (α × β) where
  mass := fun ab => P.mass ab.1 * (K ab.1).mass ab.2
  nonneg := fun ab => mul_nonneg (P.nonneg ab.1) ((K ab.1).nonneg ab.2)
  total := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, FiniteLaw.total, mul_one, P.total]

def FiniteLaw.bind (P : FiniteLaw α) (K : α → FiniteLaw β) : FiniteLaw β where
  mass := fun b => ∑ a, P.mass a * (K a).mass b
  nonneg := fun b => Finset.sum_nonneg (fun a _ => mul_nonneg (P.nonneg a) ((K a).nonneg b))
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, FiniteLaw.total, mul_one, P.total]

theorem FiniteLaw.compProd_expect (P : FiniteLaw α) (K : α → FiniteLaw β) (f : α × β → ℝ) :
    (∑ ab, (P.compProd K).mass ab * f ab) =
      ∑ a, P.mass a * ∑ b, (K a).mass b * f (a, b) := by
  simp only [FiniteLaw.compProd, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem FiniteLaw.bind_expect (P : FiniteLaw α) (K : α → FiniteLaw β) (f : β → ℝ) :
    (∑ b, (P.bind K).mass b * f b) = ∑ a, P.mass a * ∑ b, (K a).mass b * f b := by
  simp only [FiniteLaw.bind, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

theorem FiniteLaw.compProd_map_fst [DecidableEq α] (P : FiniteLaw α) (K : α → FiniteLaw β) :
    (P.compProd K).map Prod.fst = P := by
  apply FiniteLaw.ext_mass
  funext a
  change (∑ ab : α × β, if ab.1 = a then P.mass ab.1 * (K ab.1).mass ab.2 else 0) = P.mass a
  rw [Fintype.sum_prod_type]
  simp only [← ite_mul, ← Finset.mul_sum, FiniteLaw.total, mul_one]
  simp
  rw [← Finset.mul_sum, (K a).total, mul_one]

theorem FiniteLaw.compProd_map_snd [DecidableEq β] (P : FiniteLaw α) (K : α → FiniteLaw β) :
    (P.compProd K).map Prod.snd = P.bind K := by
  apply FiniteLaw.ext_mass
  funext b
  change (∑ ab : α × β, if ab.2 = b then P.mass ab.1 * (K ab.1).mass ab.2 else 0) =
    ∑ a, P.mass a * (K a).mass b
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem FiniteLaw.entropy_compProd (P : FiniteLaw α) (K : α → FiniteLaw β) :
    (P.compProd K).entropy = P.entropy + ∑ a, P.mass a * (K a).entropy := by
  simp only [FiniteLaw.entropy_eq_sum_negMulLog, FiniteLaw.compProd, Fintype.sum_prod_type,
    Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, FiniteLaw.total,
    one_mul, ← Finset.mul_sum]

theorem FiniteLaw.compProd_condition_fst_map_snd [DecidableEq α] [DecidableEq β]
    (P : FiniteLaw α) (K : α → FiniteLaw β) (a : α) (ha : 0 < P.mass a) :
    ((P.compProd K).condition Prod.fst a).map Prod.snd = K a := by
  apply FiniteLaw.ext_mass
  funext b
  change (∑ ab : α × β,
    if ab.2 = b then ((P.compProd K).condition Prod.fst a).mass ab else 0) = (K a).mass b
  have hp : 0 < ((P.compProd K).map Prod.fst).mass a := by rwa [FiniteLaw.compProd_map_fst]
  simp_rw [FiniteLaw.condition_mass_of_pos _ Prod.fst a hp]
  rw [FiniteLaw.compProd_map_fst]
  change (∑ ab : α × β, if ab.2 = b then
    (if ab.1 = a then P.mass ab.1 * (K ab.1).mass ab.2 else 0) / P.mass a else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have he (a' : α) : (if a' = a then P.mass a' * (K a').mass b else 0) / P.mass a =
      if a' = a then (K a).mass b else 0 := by
    by_cases h : a' = a
    · subst a'
      simp only [if_true, mul_div_cancel_left₀ _ ha.ne']
    · simp only [if_neg h, zero_div]
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def FiniteLaw.sigma {κ : α → Type*} [∀ a, Fintype (κ a)]
    (P : FiniteLaw α) (K : (a : α) → FiniteLaw (κ a)) : FiniteLaw (Σ a, κ a) where
  mass := fun av => P.mass av.1 * (K av.1).mass av.2
  nonneg := fun av => mul_nonneg (P.nonneg av.1) ((K av.1).nonneg av.2)
  total := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ a, P.mass a := by
        apply Finset.sum_congr rfl
        intro a _
        change (∑ v : κ a, P.mass a * (K a).mass v) = P.mass a
        rw [← Finset.mul_sum, (K a).total, mul_one]
      _ = 1 := P.total

theorem FiniteLaw.sigma_expect {κ : α → Type*} [∀ a, Fintype (κ a)]
    (P : FiniteLaw α) (K : (a : α) → FiniteLaw (κ a)) (f : (Σ a, κ a) → ℝ) :
    (∑ av, (P.sigma K).mass av * f av) =
      ∑ a, P.mass a * ∑ v, (K a).mass v * f ⟨a, v⟩ := by
  simp only [FiniteLaw.sigma, Fintype.sum_sigma, Finset.mul_sum, mul_assoc]

theorem FiniteLaw.sigma_map_fst [DecidableEq α] {κ : α → Type*} [∀ a, Fintype (κ a)]
    (P : FiniteLaw α) (K : (a : α) → FiniteLaw (κ a)) : (P.sigma K).map Sigma.fst = P := by
  apply FiniteLaw.ext_mass
  funext a
  change (∑ av : Σ a, κ a, if av.1 = a then P.mass av.1 * (K av.1).mass av.2 else 0) = P.mass a
  rw [Fintype.sum_sigma]
  simp only [← ite_mul, ← Finset.mul_sum, FiniteLaw.total, mul_one]
  simp
  rw [← Finset.mul_sum, (K a).total, mul_one]

end EllipticLaw.Section4
