module

public import EllipticLaw.Basic

/-!
# Appendix A.1: only few long cycles fit in a permutation
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_cycle_support_card (σ : Equiv.Perm ι) :
    (∑ c ∈ σ.cycleFactorsFinset, c.support.card) = σ.support.card := by
  change σ.cycleType.sum = σ.support.card
  exact Equiv.Perm.sum_cycleType σ

theorem long_cycle_count_mul_le (σ : Equiv.Perm ι) (k : ℕ) :
    k * (σ.cycleFactorsFinset.filter (fun c => k ≤ c.support.card)).card ≤ Fintype.card ι := by
  let C := σ.cycleFactorsFinset.filter (fun c => k ≤ c.support.card)
  calc
    _ = ∑ c ∈ C, k := by simp [C, Nat.mul_comm]
    _ ≤ ∑ c ∈ C, c.support.card := Finset.sum_le_sum (fun c hc => (Finset.mem_filter.mp hc).2)
    _ ≤ ∑ c ∈ σ.cycleFactorsFinset, c.support.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = σ.support.card := sum_cycle_support_card σ
    _ ≤ _ := Finset.card_le_univ _

theorem long_cycle_count_le (σ : Equiv.Perm ι) {k : ℕ} (hk : 0 < k) :
    ((σ.cycleFactorsFinset.filter (fun c => k ≤ c.support.card)).card : ℝ) ≤
      (Fintype.card ι : ℝ) / k := by
  apply (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mpr
  have h : (k : ℝ) * ((σ.cycleFactorsFinset.filter (fun c => k ≤ c.support.card)).card : ℝ) ≤
      Fintype.card ι := by exact_mod_cast long_cycle_count_mul_le σ k
  simpa only [mul_comm] using h

theorem long_cycle_absolute_sum_le (σ : Equiv.Perm ι) {k : ℕ} (hk : 0 < k)
    (ℓ : Equiv.Perm ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hℓ : ∀ c ∈ σ.cycleFactorsFinset, k ≤ c.support.card → |ℓ c| ≤ L) :
    (∑ c ∈ σ.cycleFactorsFinset.filter (fun c => k ≤ c.support.card), |ℓ c|) ≤
      L * ((Fintype.card ι : ℝ) / k) := by
  calc
    _ ≤ ∑ _c ∈ σ.cycleFactorsFinset.filter (fun c => k ≤ c.support.card), L :=
      Finset.sum_le_sum (fun c hc => hℓ c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
    _ = L * ((σ.cycleFactorsFinset.filter (fun c => k ≤ c.support.card)).card : ℝ) := by
      simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (long_cycle_count_le σ hk) hL

end EllipticLaw
