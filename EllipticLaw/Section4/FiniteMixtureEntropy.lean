module

public import EllipticLaw.Section4.FiniteLawKernels
public import EllipticLaw.Section4.ConditionalVariableEntropy

/-! # Conditional entropy and concavity for actual finite mixtures -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem FiniteLaw.compProd_conditionalEntropy (P : FiniteLaw α) (K : α → FiniteLaw β) :
    (P.compProd K).conditionalVariableEntropy Prod.snd Prod.fst = ∑ a, P.mass a * (K a).entropy := by
  unfold FiniteLaw.conditionalVariableEntropy
  rw [FiniteLaw.compProd_map_fst]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : P.mass a = 0
  · simp only [ha, zero_mul]
  · rw [FiniteLaw.compProd_condition_fst_map_snd P K a (lt_of_le_of_ne (P.nonneg a) (Ne.symm ha))]

theorem FiniteLaw.entropy_mixture_lower (P : FiniteLaw α) (K : α → FiniteLaw β) :
    (∑ a, P.mass a * (K a).entropy) ≤ (P.bind K).entropy := by
  have hh := (P.compProd K).entropy_joint_le
  rw [FiniteLaw.entropy_compProd, FiniteLaw.compProd_map_fst, FiniteLaw.compProd_map_snd] at hh
  linarith

end EllipticLaw.Section4
