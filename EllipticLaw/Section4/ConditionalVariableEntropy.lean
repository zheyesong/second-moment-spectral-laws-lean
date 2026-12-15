module

public import EllipticLaw.Section4.ConditionalLawMaps
public import EllipticLaw.Section4.FiniteJointEntropy

/-! # Entropy of observables conditioned on a finite reveal record -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

def FiniteLaw.conditionalVariableEntropy [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) : ℝ :=
  ∑ c, (P.map g).mass c * ((P.condition g c).map f).entropy

theorem FiniteLaw.conditionalVariableEntropy_nonneg [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) : 0 ≤ P.conditionalVariableEntropy f g :=
  Finset.sum_nonneg (fun c _ => mul_nonneg ((P.map g).nonneg c)
    (((P.condition g c).map f).entropy_nonneg))

theorem FiniteLaw.conditionalEntropy_pair_snd [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) :
    (P.map (fun a => (f a, g a))).conditionalEntropy Prod.snd = P.conditionalVariableEntropy f g := by
  have hm : (P.map (fun a => (f a, g a))).map Prod.snd = P.map g := by
    rw [FiniteLaw.map_comp]
    rfl
  unfold FiniteLaw.conditionalEntropy FiniteLaw.conditionalVariableEntropy
  rw [hm]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : (P.map g).mass c = 0
  · simp only [hc, zero_mul]
  · have hp := lt_of_le_of_ne ((P.map g).nonneg c) (Ne.symm hc)
    have he := P.map_condition (fun a => (f a, g a)) Prod.snd c
    have he' : (P.condition g c).map (fun a => (f a, g a)) =
        (P.map (fun a => (f a, g a))).condition Prod.snd c := by
      simpa only [Function.comp_def] using! he
    rw [← he', P.condition_pair_entropy f g c hp]

theorem FiniteLaw.entropy_pair_chain_rule [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) :
    (P.map (fun a => (f a, g a))).entropy = (P.map g).entropy + P.conditionalVariableEntropy f g := by
  have hh := (P.map (fun a => (f a, g a))).entropy_chain_rule Prod.snd
  rw [P.conditionalEntropy_pair_snd f g, FiniteLaw.map_comp] at hh
  simpa only [Function.comp_def] using! hh

theorem FiniteLaw.conditionalVariableEntropy_eq_sub [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) :
    P.conditionalVariableEntropy f g =
      (P.map (fun a => (f a, g a))).entropy - (P.map g).entropy := by
  linarith [P.entropy_pair_chain_rule f g]

theorem FiniteLaw.conditionalVariableEntropy_le [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) :
    P.conditionalVariableEntropy f g ≤ (P.map f).entropy := by
  have hl := P.entropy_pair_le f g
  have he := P.entropy_pair_chain_rule f g
  linarith

theorem FiniteLaw.mutualInformation_eq_entropy_sub_conditional [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) :
    P.mutualInformation f g = (P.map f).entropy - P.conditionalVariableEntropy f g := by
  unfold FiniteLaw.mutualInformation
  rw [P.entropy_pair_chain_rule f g]
  ring

theorem FiniteLaw.entropy_triple_assoc [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) (r : α → δ) :
    (P.map (fun a => ((f a, g a), r a))).entropy =
      (P.map (fun a => (f a, (g a, r a)))).entropy := by
  have hh := (P.map (fun a => ((f a, g a), r a))).entropy_map_of_injective
    (Equiv.prodAssoc β γ δ) (Equiv.prodAssoc β γ δ).injective
  simpa only [FiniteLaw.map_comp, Function.comp_def, Equiv.prodAssoc_apply] using! hh.symm

theorem FiniteLaw.conditionalVariableEntropy_chain [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) (r : α → δ) :
    P.conditionalVariableEntropy (fun a => (f a, g a)) r =
      P.conditionalVariableEntropy g r + P.conditionalVariableEntropy f (fun a => (g a, r a)) := by
  rw [P.conditionalVariableEntropy_eq_sub, P.conditionalVariableEntropy_eq_sub,
    P.conditionalVariableEntropy_eq_sub, P.entropy_triple_assoc f g r]
  ring

def FiniteLaw.conditionalMutualInformation [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) (r : α → δ) : ℝ :=
  ∑ c, (P.map r).mass c * (P.condition r c).mutualInformation f g

theorem FiniteLaw.conditionalMutualInformation_nonneg [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) (r : α → δ) :
    0 ≤ P.conditionalMutualInformation f g r :=
  Finset.sum_nonneg (fun c _ => mul_nonneg ((P.map r).nonneg c)
    ((P.condition r c).mutualInformation_nonneg f g))

theorem FiniteLaw.conditionalMutualInformation_eq [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) (r : α → δ) :
    P.conditionalMutualInformation f g r = P.conditionalVariableEntropy f r +
      P.conditionalVariableEntropy g r - P.conditionalVariableEntropy (fun a => (f a, g a)) r := by
  simp only [FiniteLaw.conditionalMutualInformation, FiniteLaw.mutualInformation,
    mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    FiniteLaw.conditionalVariableEntropy]

theorem FiniteLaw.conditionalMutualInformation_entropy_drop [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] (P : FiniteLaw α) (f : α → β) (g : α → γ) (r : α → δ) :
    P.conditionalMutualInformation f g r = P.conditionalVariableEntropy f r -
      P.conditionalVariableEntropy f (fun a => (g a, r a)) := by
  rw [P.conditionalMutualInformation_eq, P.conditionalVariableEntropy_chain]
  ring

end EllipticLaw.Section4
