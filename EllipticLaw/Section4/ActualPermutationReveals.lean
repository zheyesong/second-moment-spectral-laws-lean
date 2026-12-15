module

public import EllipticLaw.Section4.PermutationRevealBudget
public import EllipticLaw.Section4.FiniteMixtureEntropy

/-! # The literal conditional information and covariance bounds (4.29)–(4.30)

The joint finite law has the original permutation marginal. Its record law
selects a uniform depth and uniform indices with replacement, recording the
actual activity bits; the posterior correspondence is proved.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι] [DecidableEq α] [DecidableEq ι]

theorem randomRevealJoint_conditionalEntropy (P : FiniteLaw α) (bits : ι → α → Bool)
    (m : ℕ) (hm : 0 < m) :
    (randomRevealJoint P bits m hm).conditionalVariableEntropy Prod.snd Prod.fst =
      randomRevealAverage P bits m hm (fun Q => Q.entropy) := by
  rw [randomRevealJoint, FiniteLaw.compProd_conditionalEntropy]
  rfl

theorem randomRevealJoint_information_cost (P : FiniteLaw α) (bits : ι → α → Bool)
    (m : ℕ) (hm : 0 < m) :
    (randomRevealJoint P bits m hm).mutualInformation Prod.snd Prod.fst ≤ m * Real.log 2 := by
  rw [FiniteLaw.mutualInformation_eq_entropy_sub_conditional, randomRevealJoint_original_marginal,
    randomRevealJoint_conditionalEntropy]
  exact randomReveal_information_cost P bits m hm

theorem randomRevealJoint_conditional_average (P : FiniteLaw α) (bits : ι → α → Bool)
    (m : ℕ) (hm : 0 < m) (F : FiniteLaw α → ℝ) :
    (∑ r, ((randomRevealJoint P bits m hm).map Prod.fst).mass r *
      F (((randomRevealJoint P bits m hm).condition Prod.fst r).map Prod.snd)) =
        randomRevealAverage P bits m hm F := by
  rw [randomRevealJoint_record_marginal]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : (randomRevealLaw P bits m hm).mass r = 0
  · simp only [hr, zero_mul]
  · rw [randomRevealJoint_actual_posterior P bits m hm r
      (lt_of_le_of_ne ((randomRevealLaw P bits m hm).nonneg r) (Ne.symm hr))]

theorem permutation_reveal_conditional_covariance_bound (P : FiniteLaw (Equiv.Perm ι))
    (m : ℕ) (hm : 0 < m) :
    (∑ r, ((randomRevealJoint P permutationActivityBit m hm).map Prod.fst).mass r *
      profileFrobeniusSq (activityCovariance
        (((randomRevealJoint P permutationActivityBit m hm).condition Prod.fst r).map Prod.snd))) ≤
      (Fintype.card ι : ℝ) ^ 2 * Real.log 2 / (8 * m) := by
  rw [randomRevealJoint_record_marginal]
  calc
    _ = randomRevealAverage P permutationActivityBit m hm
        (fun Q => profileFrobeniusSq (activityCovariance Q)) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : (randomRevealLaw P permutationActivityBit m hm).mass r = 0
      · simp only [hr, zero_mul]
      · rw [randomRevealJoint_actual_posterior P permutationActivityBit m hm r
          (lt_of_le_of_ne ((randomRevealLaw P permutationActivityBit m hm).nonneg r) (Ne.symm hr))]
    _ ≤ _ := permutation_reveal_covariance_bound P m hm

end EllipticLaw.Section4
