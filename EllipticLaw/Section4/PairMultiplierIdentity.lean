module

public import EllipticLaw.Section4.LongPairComponents

/-! # The literal cycle/shared-edge multiplier of Lemma 2.7 -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem truncatedPairMultiplier_zero (k : Profile ι) (p : Equiv.Perm ι × Equiv.Perm ι) :
    truncatedPairMultiplier k 0 p = ∏ i, if p.1 i = p.2 i then k i (p.1 i) else 1 := by
  classical
  unfold truncatedPairMultiplier pairComponents
  rw [Finset.prod_filter, Fintype.prod_sum_type]
  have hCycle : (∏ c : AlternatingComponent ι,
      if componentOccurs p (Sum.inr c) then truncatedComponentFactor k 0 (Sum.inr c) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro c _
    change (if componentOccurs p (Sum.inr c) then (if c.1.1.support.card < 0 then (3 : ℝ) else 1) else 1) = 1
    simp
  rw [hCycle, mul_one, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  simp only [componentOccurs, truncatedComponentFactor]
  by_cases hi : p.1 i = p.2 i
  · simp only [← hi, and_self, ite_true]
    simp
  · rw [if_neg hi]
    apply Finset.prod_eq_one
    intro j _
    have hn : ¬ (p.1 i = j ∧ p.2 i = j) := by
      rintro ⟨h₁, h₂⟩
      exact hi (h₁.trans h₂.symm)
    rw [if_neg hn]

theorem fullPairMultiplier_eq_cycle_shared_product (k : Profile ι)
    (p : Equiv.Perm ι × Equiv.Perm ι) :
    fullPairMultiplier k p = (3 : ℝ) ^ (p.2⁻¹ * p.1).cycleFactorsFinset.card *
      ∏ i, if p.1 i = p.2 i then k i (p.1 i) else 1 := by
  rw [fullPairMultiplier_long_factor k p 0, long_pair_components_card, truncatedPairMultiplier_zero]
  simp

end EllipticLaw.Section4
