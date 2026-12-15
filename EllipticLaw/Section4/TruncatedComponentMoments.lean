module

public import EllipticLaw.Section4.MarkedPairComponents
public import EllipticLaw.Section4.FinitePowerMoments
public import EllipticLaw.Section4.ShortAlternatingCycles

/-! # Integer moments of shared-edge and short-cycle factors -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def truncatedComponentFactor (k : Profile ι) (L : ℕ) : PairComponent ι → ℝ
  | Sum.inl e => k e.1 e.2
  | Sum.inr c => if c.1.1.support.card < L then 3 else 1

theorem truncatedComponentFactor_one_le (k : Profile ι) (hk : ∀ i j, 1 ≤ k i j)
    (L : ℕ) (c : PairComponent ι) : 1 ≤ truncatedComponentFactor k L c := by
  cases c with
  | inl e => exact hk e.1 e.2
  | inr c => change 1 ≤ if c.1.1.support.card < L then (3 : ℝ) else 1; split_ifs <;> norm_num

def truncatedPairMultiplier (k : Profile ι) (L : ℕ) (p : Equiv.Perm ι × Equiv.Perm ι) : ℝ :=
  ∏ c ∈ pairComponents p, truncatedComponentFactor k L c

theorem truncatedPairMultiplier_one_le (k : Profile ι) (hk : ∀ i j, 1 ≤ k i j)
    (L : ℕ) (p : Equiv.Perm ι × Equiv.Perm ι) : 1 ≤ truncatedPairMultiplier k L p :=
  Finset.one_le_prod₀ (fun c _ => truncatedComponentFactor_one_le k hk L c)

theorem short_cycle_subtype_sum (T : Profile ι) (L : ℕ) :
    (∑ c : {c : Equiv.Perm ι // c.IsCycle},
      if c.1.support.card < L then permutationActivity T c.1.support c.1 else 0) =
      ∑ c ∈ shortCycles L, permutationActivity T c.support c := by
  classical
  have he := Finset.sum_subtype (Finset.univ.filter (fun c : Equiv.Perm ι => c.IsCycle))
    (p := fun c : Equiv.Perm ι => c.IsCycle) (F := cyclicPermutation_fintype ι)
    (fun c => by simp) (fun c : Equiv.Perm ι =>
      if c.support.card < L then permutationActivity T c.support c else 0)
  rw [← he]
  simp only [shortCycles, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : c.IsCycle <;> by_cases hl : c.support.card < L <;> simp [hc, hl]

theorem truncated_component_power_activity_bound (T k : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hk : ∀ i j, 1 ≤ k i j) {K : ℝ} (hK : 3 ≤ K) (hkK : ∀ i j, k i j ≤ K) (L m : ℕ) :
    (∑ c : PairComponent ι, (truncatedComponentFactor k L c ^ m - 1) * componentWeight T c) ≤
      K ^ m * ((∑ i, ∑ j, (k i j - 1) * T i j ^ 2) +
        ∑ c ∈ shortCycles L, permutationActivity (alternatingRowKernel T) c.support c) := by
  classical
  rw [Fintype.sum_sum_type]
  have hEdge : (∑ e : ι × ι, (truncatedComponentFactor k L (Sum.inl e) ^ m - 1) * componentWeight T (Sum.inl e)) ≤
      K ^ m * ∑ i, ∑ j, (k i j - 1) * T i j ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hh := mul_le_mul_of_nonneg_right
      (pow_excess_le_upper_power_mul_excess (hk i j) (hkK i j) (by linarith : 2 ≤ K) m) (sq_nonneg (T i j))
    simpa only [truncatedComponentFactor, componentWeight, mul_assoc] using! hh
  have hCycle : (∑ c : AlternatingComponent ι,
      (truncatedComponentFactor k L (Sum.inr c) ^ m - 1) * componentWeight T (Sum.inr c)) ≤
      K ^ m * ∑ c ∈ shortCycles L, permutationActivity (alternatingRowKernel T) c.support c := by
    rw [Fintype.sum_sigma, ← short_cycle_subtype_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    change (∑ g : CycleColumnPattern ι c.1,
      ((if c.1.support.card < L then (3 : ℝ) else 1) ^ m - 1) * componentWeight T (Sum.inr ⟨c, g⟩)) ≤ _
    rw [← Finset.mul_sum, sum_alternating_component_weights]
    by_cases hc : c.1.support.card < L
    · simp only [hc, ite_true]
      apply mul_le_mul_of_nonneg_right _ (permutationActivity_nonneg _ (alternatingRowKernel_nonneg T hT) _ _)
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hK m
      linarith
    · simp only [hc, ite_false, one_pow, sub_self, zero_mul, mul_zero, le_refl]
  calc
    _ ≤ K ^ m * (∑ i, ∑ j, (k i j - 1) * T i j ^ 2) +
        K ^ m * ∑ c ∈ shortCycles L, permutationActivity (alternatingRowKernel T) c.support c := add_le_add hEdge hCycle
    _ = _ := by ring

theorem truncated_pair_multiplier_power_bound (T k : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hZ : 0 < Matrix.permanent T) (hrow : ∀ i, ∑ j, T i j ≤ 1)
    (hk : ∀ i j, 1 ≤ k i j) {K : ℝ} (hK : 3 ≤ K) (hkK : ∀ i j, k i j ≤ K) (L m : ℕ) :
    (∑ p, (permutationPairLaw T hT hZ).mass p * truncatedPairMultiplier k L p ^ m) ≤
      (1 / Matrix.permanent T ^ 2) * Real.exp (K ^ m *
        ((∑ i, ∑ j, (k i j - 1) * T i j ^ 2) +
          ∑ c ∈ shortCycles L, permutationActivity (alternatingRowKernel T) c.support c)) := by
  let v := fun c : PairComponent ι => truncatedComponentFactor k L c ^ m - 1
  have hv (c : PairComponent ι) : 0 ≤ v c := by
    dsimp [v]
    have hh : 1 ≤ truncatedComponentFactor k L c ^ m := one_le_pow₀ (truncatedComponentFactor_one_le k hk L c)
    linarith
  have hh := marked_pair_components_exponential_bound T hT hZ hrow v hv
  have he (p : Equiv.Perm ι × Equiv.Perm ι) :
      (∏ c ∈ pairComponents p, (1 + v c)) = truncatedPairMultiplier k L p ^ m := by
    simp only [v, add_sub_cancel, truncatedPairMultiplier, Finset.prod_pow]
  simp_rw [he] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (truncated_component_power_activity_bound T k hT hk hK hkK L m)

end EllipticLaw.Section4
