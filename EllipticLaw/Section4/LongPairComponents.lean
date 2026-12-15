module

public import EllipticLaw.Section4.TruncatedComponentMoments

/-! # The long-cycle factor for the actual pair of permutations -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def componentIsLong (L : ℕ) : PairComponent ι → Prop
  | Sum.inl _ => False
  | Sum.inr c => L ≤ c.1.1.support.card

def componentCycle : PairComponent ι → Equiv.Perm ι
  | Sum.inl _ => 1
  | Sum.inr c => c.1.1

def longPairComponents (p : Equiv.Perm ι × Equiv.Perm ι) (L : ℕ) : Finset (PairComponent ι) := by
  classical
  exact (pairComponents p).filter (componentIsLong L)

def actualCycleComponent (p : Equiv.Perm ι × Equiv.Perm ι)
    (c : Equiv.Perm ι) (hc : c.IsCycle) : AlternatingComponent ι :=
  ⟨⟨c, hc⟩, ⟨fun i => if i ∈ c.support then p.1 i else i, by intro i hi; simp [hi]⟩⟩

theorem long_pair_components_card (p : Equiv.Perm ι × Equiv.Perm ι) (L : ℕ) :
    (longPairComponents p L).card =
      ((p.2⁻¹ * p.1).cycleFactorsFinset.filter (fun c => L ≤ c.support.card)).card := by
  classical
  apply Finset.card_bij (fun c _ => componentCycle c)
  · intro c hc
    have hh := Finset.mem_filter.mp hc
    cases c with
    | inl e => exact False.elim hh.2
    | inr c => exact Finset.mem_filter.mpr ⟨((mem_pairComponents p _).mp hh.1).1, hh.2⟩
  · intro c hc d hd he
    have hcp := (mem_pairComponents p c).mp (Finset.mem_filter.mp hc).1
    have hdp := (mem_pairComponents p d).mp (Finset.mem_filter.mp hd).1
    cases c with
    | inl e => exact False.elim (Finset.mem_filter.mp hc).2
    | inr c =>
      cases d with
      | inl e => exact False.elim (Finset.mem_filter.mp hd).2
      | inr d => exact congrArg Sum.inr (occurring_cycle_column_unique p c d hcp hdp he)
  · intro c hc
    obtain ⟨hc, hlen⟩ := Finset.mem_filter.mp hc
    let a := actualCycleComponent p c (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    refine ⟨Sum.inr a, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_pairComponents p _).mpr ?_, hlen⟩
    refine ⟨hc, ?_⟩
    intro i hi
    change i ∈ c.support at hi
    simp only [a, actualCycleComponent, if_pos hi]

theorem long_pair_components_count_bound (p : Equiv.Perm ι × Equiv.Perm ι)
    {L : ℕ} (hL : 0 < L) :
    ((longPairComponents p L).card : ℝ) ≤ Fintype.card ι / (L : ℝ) := by
  rw [long_pair_components_card]
  exact long_cycle_count_le _ hL

def fullComponentFactor (k : Profile ι) : PairComponent ι → ℝ
  | Sum.inl e => k e.1 e.2
  | Sum.inr _ => 3

def fullPairMultiplier (k : Profile ι) (p : Equiv.Perm ι × Equiv.Perm ι) : ℝ :=
  ∏ c ∈ pairComponents p, fullComponentFactor k c

theorem fullPairMultiplier_one_le (k : Profile ι) (hk : ∀ i j, 1 ≤ k i j)
    (p : Equiv.Perm ι × Equiv.Perm ι) : 1 ≤ fullPairMultiplier k p := by
  apply Finset.one_le_prod₀
  intro c _
  cases c with
  | inl e => exact hk e.1 e.2
  | inr c => change (1 : ℝ) ≤ 3; norm_num

theorem fullPairMultiplier_long_factor (k : Profile ι) (p : Equiv.Perm ι × Equiv.Perm ι) (L : ℕ) :
    fullPairMultiplier k p = (3 : ℝ) ^ (longPairComponents p L).card * truncatedPairMultiplier k L p := by
  classical
  have he (c : PairComponent ι) : fullComponentFactor k c =
      (if componentIsLong L c then 3 else 1) * truncatedComponentFactor k L c := by
    cases c with
    | inl e => simp only [fullComponentFactor, componentIsLong, ite_false, truncatedComponentFactor, one_mul]
    | inr c =>
      by_cases hlen : c.1.1.support.card < L
      · have hn : ¬ L ≤ c.1.1.support.card := by omega
        simp only [fullComponentFactor, componentIsLong, truncatedComponentFactor, if_pos hlen, if_neg hn, one_mul]
      · have hn : L ≤ c.1.1.support.card := by omega
        simp only [fullComponentFactor, componentIsLong, truncatedComponentFactor, if_neg hlen, if_pos hn, mul_one]
  unfold fullPairMultiplier
  simp_rw [he]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
  simp only [longPairComponents, Finset.prod_const, truncatedPairMultiplier]

theorem fullPairMultiplier_le_long_exp (k : Profile ι) (hk : ∀ i j, 1 ≤ k i j)
    (p : Equiv.Perm ι × Equiv.Perm ι) {L : ℕ} (hL : 0 < L) :
    fullPairMultiplier k p ≤ Real.exp (Fintype.card ι * Real.log 3 / (L : ℝ)) * truncatedPairMultiplier k L p := by
  rw [fullPairMultiplier_long_factor k p L]
  apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one (truncatedPairMultiplier_one_le k hk L p))
  have he : (3 : ℝ) ^ (longPairComponents p L).card =
      Real.exp ((longPairComponents p L).card * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [he]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right (long_pair_components_count_bound p hL)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
  convert hh using 1 <;> ring

end EllipticLaw.Section4
