module

public import EllipticLaw.Section4.FiniteVectorEntropy

/-! # Binary reveal costs and conditional information bounds -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

theorem FiniteLaw.entropy_bool (P : FiniteLaw Bool) : P.entropy = Real.binEntropy (P.mass true) := by
  have ht : P.mass false + P.mass true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using P.total
  have hf : P.mass false = 1 - P.mass true := by linarith
  rw [FiniteLaw.entropy_eq_sum_negMulLog, Fintype.sum_bool,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hf]

theorem FiniteLaw.entropy_bool_le (P : FiniteLaw Bool) : P.entropy ≤ Real.log 2 := by
  rw [P.entropy_bool]
  exact Real.binEntropy_le_log_two

theorem FiniteLaw.conditionalVariableEntropy_bool_le [DecidableEq γ]
    (P : FiniteLaw α) (f : α → Bool) (r : α → γ) :
    P.conditionalVariableEntropy f r ≤ Real.log 2 := by
  calc
    _ ≤ ∑ c, (P.map r).mass c * Real.log 2 := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left (((P.condition r c).map f).entropy_bool_le) ((P.map r).nonneg c)
    _ = _ := by rw [← Finset.sum_mul, (P.map r).total, one_mul]

theorem FiniteLaw.conditionalMutualInformation_le_right_entropy [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → Bool) (r : α → γ) :
    P.conditionalMutualInformation f g r ≤ P.conditionalVariableEntropy g r := by
  have hc := P.conditionalVariableEntropy_chain g f r
  have he := P.conditionalMutualInformation_eq f g r
  have hs : P.conditionalVariableEntropy (fun a => (f a, g a)) r =
      P.conditionalVariableEntropy (fun a => (g a, f a)) r := by
    unfold FiniteLaw.conditionalVariableEntropy
    apply Finset.sum_congr rfl
    intro c _
    rw [(P.condition r c).entropy_pair_comm f g]
  have hn := P.conditionalVariableEntropy_nonneg g (fun a => (f a, r a))
  rw [hs] at he
  linarith

theorem FiniteLaw.conditionalMutualInformation_binary_le [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → Bool) (r : α → γ) :
    P.conditionalMutualInformation f g r ≤ Real.log 2 :=
  (P.conditionalMutualInformation_le_right_entropy f g r).trans
    (P.conditionalVariableEntropy_bool_le g r)

theorem FiniteLaw.entropy_binary_vector_le [DecidableEq ι]
    (P : FiniteLaw α) (f : α → ι → Bool) :
    (P.map f).entropy ≤ Fintype.card ι * Real.log 2 := by
  apply (P.entropy_vector_le f).trans
  calc
    (∑ i, (P.map (fun a => f a i)).entropy) ≤ ∑ _i : ι, Real.log 2 :=
      Finset.sum_le_sum (fun i _ => (P.map (fun a => f a i)).entropy_bool_le)
    _ = _ := by simp

theorem FiniteLaw.binary_record_information_cost [DecidableEq ι]
    (P : FiniteLaw α) (f : α → ι → Bool) :
    P.entropy - P.conditionalEntropy f ≤ Fintype.card ι * Real.log 2 := by
  have he := P.entropy_chain_rule f
  have hh := P.entropy_binary_vector_le f
  linarith

end EllipticLaw.Section4
