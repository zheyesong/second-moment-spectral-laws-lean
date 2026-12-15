module

public import EllipticLaw.Section4.FiniteRelativeEntropy

/-! # Joint entropy, subadditivity and finite mutual information -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem FiniteLaw.joint_support_product [DecidableEq α] [DecidableEq β]
    (P : FiniteLaw (α × β)) (ab : α × β)
    (h : ((P.map Prod.fst).prod (P.map Prod.snd)).mass ab = 0) : P.mass ab = 0 := by
  change (P.map Prod.fst).mass ab.1 * (P.map Prod.snd).mass ab.2 = 0 at h
  rcases mul_eq_zero.mp h with h | h
  · exact P.mass_eq_zero_of_map_mass_eq_zero Prod.fst h rfl
  · exact P.mass_eq_zero_of_map_mass_eq_zero Prod.snd h rfl

theorem FiniteLaw.relativeEntropy_product_marginals [DecidableEq α] [DecidableEq β]
    (P : FiniteLaw (α × β)) :
    P.relativeEntropy ((P.map Prod.fst).prod (P.map Prod.snd)) =
      (P.map Prod.fst).entropy + (P.map Prod.snd).entropy - P.entropy := by
  let R := P.map Prod.fst
  let C := P.map Prod.snd
  have ht (ab : α × β) :
      P.mass ab * Real.log ((R.prod C).mass ab) =
        P.mass ab * Real.log (R.mass ab.1) + P.mass ab * Real.log (C.mass ab.2) := by
    by_cases hp : P.mass ab = 0
    · simp only [hp, zero_mul, zero_add]
    · have hp0 := lt_of_le_of_ne (P.nonneg ab) (Ne.symm hp)
      have hr := P.map_mass_pos Prod.fst hp0
      have hc := P.map_mass_pos Prod.snd hp0
      change P.mass ab * Real.log (R.mass ab.1 * C.mass ab.2) = _
      rw [Real.log_mul hr.ne' hc.ne']
      ring
  have henergy :
      (∑ ab, P.mass ab * Real.log (((P.map Prod.fst).prod (P.map Prod.snd)).mass ab)) =
        -R.entropy + -C.entropy := by
    calc
      _ = ∑ ab, (P.mass ab * Real.log (R.mass ab.1) +
          P.mass ab * Real.log (C.mass ab.2)) := Finset.sum_congr rfl (fun ab _ => ht ab)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← P.map_expect Prod.fst (fun a => Real.log (R.mass a)),
          ← P.map_expect Prod.snd (fun b => Real.log (C.mass b))]
        simp only [R, C, FiniteLaw.entropy, neg_neg]
  rw [P.relativeEntropy_eq _ P.joint_support_product, henergy]
  change -P.entropy - ((-R.entropy) + (-C.entropy)) = R.entropy + C.entropy - P.entropy
  ring

theorem FiniteLaw.entropy_joint_le [DecidableEq α] [DecidableEq β]
    (P : FiniteLaw (α × β)) :
    P.entropy ≤ (P.map Prod.fst).entropy + (P.map Prod.snd).entropy := by
  have hh := P.relativeEntropy_nonneg _ P.joint_support_product
  rw [P.relativeEntropy_product_marginals] at hh
  linarith

theorem FiniteLaw.entropy_pair_le [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) :
    (P.map (fun a => (f a, g a))).entropy ≤ (P.map f).entropy + (P.map g).entropy := by
  have hh := (P.map (fun a => (f a, g a))).entropy_joint_le
  simpa only [FiniteLaw.map_comp, Function.comp_def] using! hh

def FiniteLaw.mutualInformation [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) : ℝ :=
  (P.map f).entropy + (P.map g).entropy - (P.map (fun a => (f a, g a))).entropy

theorem FiniteLaw.mutualInformation_nonneg [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) : 0 ≤ P.mutualInformation f g :=
  sub_nonneg.mpr (P.entropy_pair_le f g)

theorem FiniteLaw.entropy_pair_comm [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) :
    (P.map (fun a => (f a, g a))).entropy = (P.map (fun a => (g a, f a))).entropy := by
  have hh := (P.map (fun a => (f a, g a))).entropy_map_of_injective
    Prod.swap Prod.swap_injective
  simpa only [FiniteLaw.map_comp, Function.comp_def] using! hh.symm

theorem FiniteLaw.mutualInformation_comm [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) :
    P.mutualInformation f g = P.mutualInformation g f := by
  unfold FiniteLaw.mutualInformation
  rw [P.entropy_pair_comm f g]
  ring

end EllipticLaw.Section4
