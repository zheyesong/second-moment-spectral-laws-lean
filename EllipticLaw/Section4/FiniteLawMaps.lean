module

public import EllipticLaw.Section4.FiniteEntropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Finite probability laws, images, products and expectation identities -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[ext] theorem FiniteLaw.ext_mass (P Q : FiniteLaw α) (h : P.mass = Q.mass) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

def FiniteLaw.map [DecidableEq β] (P : FiniteLaw α) (f : α → β) : FiniteLaw β where
  mass := fun b => ∑ a, if f a = b then P.mass a else 0
  nonneg := fun b => Finset.sum_nonneg (fun a _ => by split_ifs; exact P.nonneg a; exact le_rfl)
  total := by
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using P.total

theorem FiniteLaw.map_mass [DecidableEq β] (P : FiniteLaw α) (f : α → β) (b : β) :
    (P.map f).mass b = ∑ a, if f a = b then P.mass a else 0 := rfl

theorem FiniteLaw.map_expect [DecidableEq β] (P : FiniteLaw α) (f : α → β) (g : β → ℝ) :
    (∑ b, (P.map f).mass b * g b) = ∑ a, P.mass a * g (f a) := by
  simp only [FiniteLaw.map, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem FiniteLaw.mass_le_map_mass [DecidableEq β] (P : FiniteLaw α) (f : α → β) (a : α) :
    P.mass a ≤ (P.map f).mass (f a) := by
  have hh := Finset.single_le_sum (s := Finset.univ)
    (f := fun b => if f b = f a then P.mass b else 0)
    (fun b _ => by split_ifs; exact P.nonneg b; exact le_rfl) (Finset.mem_univ a)
  simpa only [if_pos rfl, if_true, FiniteLaw.map_mass] using! hh

theorem FiniteLaw.map_mass_pos [DecidableEq β] (P : FiniteLaw α) (f : α → β) {a : α}
    (ha : 0 < P.mass a) : 0 < (P.map f).mass (f a) :=
  ha.trans_le (P.mass_le_map_mass f a)

theorem FiniteLaw.mass_eq_zero_of_map_mass_eq_zero [DecidableEq β]
    (P : FiniteLaw α) (f : α → β) {a : α} {b : β}
    (hb : (P.map f).mass b = 0) (hab : f a = b) : P.mass a = 0 := by
  have hh := P.mass_le_map_mass f a
  rw [hab, hb] at hh
  exact le_antisymm hh (P.nonneg a)

theorem FiniteLaw.map_id [DecidableEq α] (P : FiniteLaw α) : P.map id = P := by
  apply FiniteLaw.ext_mass
  funext a
  simp [FiniteLaw.map]

theorem FiniteLaw.map_comp [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  apply FiniteLaw.ext_mass
  funext c
  have hh := P.map_expect f (fun b => if g b = c then 1 else 0)
  simpa only [FiniteLaw.map_mass, mul_ite, mul_one, mul_zero, Function.comp_def] using hh

def FiniteLaw.prod (P : FiniteLaw α) (Q : FiniteLaw β) : FiniteLaw (α × β) where
  mass := fun ab => P.mass ab.1 * Q.mass ab.2
  nonneg := fun ab => mul_nonneg (P.nonneg ab.1) (Q.nonneg ab.2)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, Q.total, mul_one, P.total]

theorem FiniteLaw.prod_mass (P : FiniteLaw α) (Q : FiniteLaw β) (a : α) (b : β) :
    (P.prod Q).mass (a, b) = P.mass a * Q.mass b := rfl

theorem FiniteLaw.prod_map_fst [DecidableEq α] (P : FiniteLaw α) (Q : FiniteLaw β) :
    (P.prod Q).map Prod.fst = P := by
  apply FiniteLaw.ext_mass
  funext a
  change (∑ ab : α × β, if ab.1 = a then P.mass ab.1 * Q.mass ab.2 else 0) = P.mass a
  rw [Fintype.sum_prod_type]
  simp only [← ite_mul, ← Finset.mul_sum, Q.total, mul_one]
  simp
  rw [← Finset.mul_sum, Q.total, mul_one]

theorem FiniteLaw.prod_map_snd [DecidableEq β] (P : FiniteLaw α) (Q : FiniteLaw β) :
    (P.prod Q).map Prod.snd = Q := by
  apply FiniteLaw.ext_mass
  funext b
  change (∑ ab : α × β, if ab.2 = b then P.mass ab.1 * Q.mass ab.2 else 0) = Q.mass b
  rw [Fintype.sum_prod_type]
  change (∑ a : α, ∑ b' : β, if b' = b then P.mass a * Q.mass b' else 0) = Q.mass b
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_mul, P.total, one_mul]

theorem FiniteLaw.entropy_eq_sum_negMulLog (P : FiniteLaw α) :
    P.entropy = ∑ a, Real.negMulLog (P.mass a) := by
  simp only [FiniteLaw.entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]

theorem FiniteLaw.entropy_prod (P : FiniteLaw α) (Q : FiniteLaw β) :
    (P.prod Q).entropy = P.entropy + Q.entropy := by
  simp only [FiniteLaw.entropy_eq_sum_negMulLog, FiniteLaw.prod, Fintype.sum_prod_type,
    Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Q.total,
    ← Finset.mul_sum, P.total, one_mul, mul_one]

theorem FiniteLaw.map_mass_apply_of_injective [DecidableEq β] (P : FiniteLaw α)
    (f : α → β) (hf : Function.Injective f) (a : α) :
    (P.map f).mass (f a) = P.mass a := by
  classical
  simp only [FiniteLaw.map_mass, hf.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem FiniteLaw.entropy_map_of_injective [DecidableEq β] (P : FiniteLaw α)
    (f : α → β) (hf : Function.Injective f) : (P.map f).entropy = P.entropy := by
  simp only [FiniteLaw.entropy]
  rw [P.map_expect f (fun b => Real.log ((P.map f).mass b))]
  simp only [P.map_mass_apply_of_injective f hf]

def FiniteLaw.dirac [DecidableEq α] (a : α) : FiniteLaw α where
  mass := fun b => if b = a then 1 else 0
  nonneg := fun b => by split_ifs <;> norm_num
  total := by simp

theorem FiniteLaw.entropy_dirac [DecidableEq α] (a : α) : (FiniteLaw.dirac a).entropy = 0 := by
  simp [FiniteLaw.entropy, FiniteLaw.dirac]

theorem FiniteLaw.map_const [DecidableEq β] (P : FiniteLaw α) (b : β) :
    P.map (fun _ => b) = FiniteLaw.dirac b := by
  apply FiniteLaw.ext_mass
  funext c
  by_cases h : b = c
  · subst c
    simp only [FiniteLaw.map_mass, if_true, P.total, FiniteLaw.dirac]
  · simp only [FiniteLaw.map_mass, if_neg h, Finset.sum_const_zero,
      FiniteLaw.dirac, if_neg (Ne.symm h)]

theorem FiniteLaw.map_eq_of_eq_on_support [DecidableEq β] (P : FiniteLaw α)
    (f g : α → β) (h : ∀ a, P.mass a ≠ 0 → f a = g a) : P.map f = P.map g := by
  apply FiniteLaw.ext_mass
  funext b
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : P.mass a = 0
  · simp only [hp, ite_self]
  · rw [h a hp]

end EllipticLaw.Section4
