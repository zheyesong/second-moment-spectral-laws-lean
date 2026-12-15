module

public import EllipticLaw.Appendix.CycleOrbit

/-! # Short-cycle activities are bounded by traces of profile powers -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false

abbrev CyclesOfLength (k : ℕ) :=
  {c : Equiv.Perm ι // c.IsCycle ∧ c.support.card = k}

instance cyclesOfLengthFintype (k : ℕ) : Fintype (CyclesOfLength (ι := ι) k) := Fintype.ofFinite _

def cyclesOfLength (k : ℕ) : Finset (Equiv.Perm ι) := by
  classical
  exact Finset.univ.filter (fun c => c.IsCycle ∧ c.support.card = k)

theorem mem_cyclesOfLength (k : ℕ) (c : Equiv.Perm ι) :
    c ∈ cyclesOfLength k ↔ c.IsCycle ∧ c.support.card = k := by
  classical
  simp [cyclesOfLength]

def cycleBase (c : Equiv.Perm ι) (hc : c.IsCycle) : ι := Classical.choose hc

theorem cycleBase_mem (c : Equiv.Perm ι) (hc : c.IsCycle) : cycleBase c hc ∈ c.support :=
  Equiv.Perm.mem_support.mpr (Classical.choose_spec hc).1

def cycleWord (n : ℕ) (c : CyclesOfLength (ι := ι) (n + 1)) : Fin (n + 1) → ι :=
  rootedCycleWord c.1 (cycleBase c.1 c.2.1) n

theorem cycleWord_injective (n : ℕ) : Function.Injective (cycleWord (ι := ι) n) := by
  intro c d h
  apply Subtype.ext
  exact rootedCycleWord_determines_cycle c.2.1 d.2.1 _ _ (cycleBase_mem _ _) (cycleBase_mem _ _)
    c.2.2 d.2.2 h

theorem cycleWord_weight (S : Profile ι) (n : ℕ) (c : CyclesOfLength (ι := ι) (n + 1)) :
    closedWalkWeight S n (cycleWord n c) = permutationActivity S c.1.support c.1 :=
  closedWalkWeight_rootedCycle S c.2.1 _ (cycleBase_mem _ _) c.2.2

theorem sum_cycle_activity_le_trace (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (n : ℕ) :
    (∑ c : CyclesOfLength (ι := ι) (n + 1), permutationActivity S c.1.support c.1) ≤
      Matrix.trace (S ^ (n + 1)) := by
  classical
  rw [← sum_closedWalkWeight]
  apply Finset.sum_le_sum_of_injOn (cycleWord n)
  · exact (cycleWord_injective n).injOn
  · exact Finset.subset_univ _
  · intro c _
    exact (cycleWord_weight S n c).symm.le
  · intro g _ _
    exact closedWalkWeight_nonneg S hS n g

theorem sum_filtered_cycle_activity_eq (S : Profile ι) (k : ℕ) :
    (∑ c ∈ cyclesOfLength k,
      permutationActivity S c.support c) =
      ∑ c : CyclesOfLength (ι := ι) k, permutationActivity S c.1.support c.1 := by
  classical
  convert! Finset.sum_subtype
    (p := fun c : Equiv.Perm ι => c.IsCycle ∧ c.support.card = k)
    (cyclesOfLength k)
    (fun c => mem_cyclesOfLength k c) (fun c => permutationActivity S c.support c) using 1

theorem sum_filtered_cycle_activity_le_trace (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ c ∈ cyclesOfLength k,
      permutationActivity S c.support c) ≤ Matrix.trace (S ^ k) := by
  rw [sum_filtered_cycle_activity_eq]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact sum_cycle_activity_le_trace S hS n

theorem sum_filtered_cycle_activity_le (S : Profile ι) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : ∀ i j, S i j ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    (∑ c ∈ cyclesOfLength k,
      permutationActivity S c.support c) ≤ (Fintype.card ι : ℝ) * ε :=
  (sum_filtered_cycle_activity_le_trace S hS.nonneg hk).trans (trace_pow_le hS hε hk)

theorem cyclesOfLength_zero : cyclesOfLength (ι := ι) 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hcyc, hcard⟩ := (mem_cyclesOfLength 0 c).mp hc
  have := hcyc.two_le_card_support
  omega

theorem sum_cycle_activity_le_all_lengths (S : Profile ι) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ i j, S i j ≤ ε) (k : ℕ) :
    (∑ c ∈ cyclesOfLength k, permutationActivity S c.support c) ≤
      (Fintype.card ι : ℝ) * ε := by
  by_cases hk : k = 0
  · subst k
    rw [cyclesOfLength_zero, Finset.sum_empty]
    positivity
  · exact sum_filtered_cycle_activity_le S hS hε (by omega)

def shortCycles (k : ℕ) : Finset (Equiv.Perm ι) := by
  classical
  exact Finset.univ.filter (fun c => c.IsCycle ∧ c.support.card < k)

theorem mem_shortCycles (k : ℕ) (c : Equiv.Perm ι) :
    c ∈ shortCycles k ↔ c.IsCycle ∧ c.support.card < k := by
  classical
  simp [shortCycles]

theorem short_cycle_activity_by_length (S : Profile ι) (r : ℕ → ℝ) (k : ℕ) :
    (∑ c ∈ shortCycles k, r c.support.card * permutationActivity S c.support c) =
      ∑ j ∈ Finset.range k, r j * ∑ c ∈ cyclesOfLength j, permutationActivity S c.support c := by
  classical
  have hm : ∀ c ∈ shortCycles (ι := ι) k, c.support.card ∈ Finset.range k := by
    intro c hc
    exact Finset.mem_range.mpr ((mem_shortCycles k c).mp hc).2
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro j hj
  have hf : (shortCycles (ι := ι) k).filter (fun c => c.support.card = j) = cyclesOfLength j := by
    ext c
    simp only [Finset.mem_filter, mem_shortCycles, mem_cyclesOfLength]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hc, he⟩
      exact ⟨⟨hc, he ▸ Finset.mem_range.mp hj⟩, he⟩
  rw [hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [((mem_cyclesOfLength j c).mp hc).2]

theorem short_cycle_activity_bound (S : Profile ι) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ i j, S i j ≤ ε)
    (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) (k : ℕ) :
    (∑ c ∈ shortCycles k, r c.support.card * permutationActivity S c.support c) ≤
      (∑ j ∈ Finset.range k, r j) * ((Fintype.card ι : ℝ) * ε) := by
  rw [short_cycle_activity_by_length, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (sum_cycle_activity_le_all_lengths S hS hε₀ hε j) (hr j)

end EllipticLaw
