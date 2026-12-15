module

public import EllipticLaw.Appendix.CycleTraceBounds

/-! # The cycle-length factor in the Appendix A.1 trace estimate

Counting every possible root of each cycle, rather than one chosen root,
gives k times its activity. The resulting rooted words inject into all closed
walks of length k.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev RootedCyclesOfLength (k : ℕ) :=
  (c : CyclesOfLength (ι := ι) k) × {a : ι // a∈c.1.support}

def rootedCycleEncoding (n : ℕ) (p : RootedCyclesOfLength (ι := ι) (n+1)) : Fin (n+1) → ι :=
  rootedCycleWord p.1.1 p.2.1 n

theorem rootedCycleEncoding_injective (n : ℕ) : Function.Injective (rootedCycleEncoding (ι := ι) n) := by
  rintro ⟨c,a⟩ ⟨d,b⟩ h
  have hcd : c=d := Subtype.ext (rootedCycleWord_determines_cycle c.2.1 d.2.1 a.1 b.1
    a.2 b.2 c.2.2 d.2.2 h)
  subst d
  have hab : a=b := by
    apply Subtype.ext
    have hh := congrFun h (0:Fin (n+1))
    simpa only [rootedCycleEncoding,rootedCycleWord,Fin.val_zero,pow_zero,Equiv.Perm.one_apply] using! hh
  subst b
  rfl

theorem rootedCycleEncoding_weight (S : Profile ι) (n : ℕ)
    (p : RootedCyclesOfLength (ι := ι) (n+1)) :
    closedWalkWeight S n (rootedCycleEncoding n p)=permutationActivity S p.1.1.support p.1.1 :=
  closedWalkWeight_rootedCycle S p.1.2.1 p.2.1 p.2.2 p.1.2.2

theorem sum_rootedCycle_activity_eq (S : Profile ι) (n : ℕ) :
    (∑ p : RootedCyclesOfLength (ι := ι) (n+1), permutationActivity S p.1.1.support p.1.1)=
      ((n+1:ℕ):ℝ)*(∑ c : CyclesOfLength (ι := ι) (n+1), permutationActivity S c.1.support c.1) := by
  classical
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ c : CyclesOfLength (ι := ι) (n+1), ((n+1:ℕ):ℝ)*permutationActivity S c.1.support c.1 := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,c.2.2]
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem sum_rootedCycle_activity_le_trace (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (n : ℕ) :
    (∑ p : RootedCyclesOfLength (ι := ι) (n+1), permutationActivity S p.1.1.support p.1.1) ≤
      Matrix.trace (S^(n+1)) := by
  classical
  rw [← sum_closedWalkWeight]
  apply Finset.sum_le_sum_of_injOn (rootedCycleEncoding n)
  · exact (rootedCycleEncoding_injective n).injOn
  · exact Finset.subset_univ _
  · intro p _
    exact (rootedCycleEncoding_weight S n p).symm.le
  · intro g _ _
    exact closedWalkWeight_nonneg S hS n g

theorem length_mul_sum_cycle_activity_le_trace (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {k : ℕ} (hk : 1 ≤ k) :
    (k:ℝ)*(∑ c ∈ cyclesOfLength k, permutationActivity S c.support c) ≤ Matrix.trace (S^k) := by
  rw [sum_filtered_cycle_activity_eq]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [← sum_rootedCycle_activity_eq]
  exact sum_rootedCycle_activity_le_trace S hS n

theorem sum_cycle_activity_le_trace_div_length (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ c ∈ cyclesOfLength k, permutationActivity S c.support c) ≤ Matrix.trace (S^k)/(k:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast (by omega : 0 < k) : (0:ℝ) < k)).mpr
  simpa only [mul_comm] using length_mul_sum_cycle_activity_le_trace S hS hk

theorem sum_cycle_activity_le_profile_div_length (S : Profile ι) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : ∀ i j, S i j ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    (∑ c ∈ cyclesOfLength k, permutationActivity S c.support c) ≤ (Fintype.card ι:ℝ)*ε/(k:ℝ) :=
  (sum_cycle_activity_le_trace_div_length S hS.nonneg hk).trans
    (div_le_div_of_nonneg_right (trace_pow_le hS hε hk) (Nat.cast_nonneg k))

end EllipticLaw
