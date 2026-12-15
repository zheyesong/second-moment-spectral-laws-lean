module

public import EllipticLaw.Section4.AlternatingComponents
public import EllipticLaw.Section4.AlternatingRowKernel

/-! # Weights of shared edges and alternating cycle components -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cycleColumnPatternEquiv (c : Equiv.Perm ι) : CycleColumnPattern ι c ≃ (c.support → ι) where
  toFun g := fun i => g.1 i
  invFun f := ⟨fun i => if hi : i ∈ c.support then f ⟨i, hi⟩ else i, by
    intro i hi
    simp [hi]⟩
  left_inv g := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ c.support
    · simp [hi]
    · simp [hi, g.2 i hi]
  right_inv f := by funext i; simp [i.2]

theorem prod_cycle_support_comp (c : Equiv.Perm ι) (f : ι → ℝ) :
    (∏ i ∈ c.support, f (c i)) = ∏ i ∈ c.support, f i := by
  apply Finset.prod_bij (fun i _ => c i)
  · intro i hi
    exact Equiv.Perm.apply_mem_support.mpr hi
  · intro i _ j _ he
    exact c.injective he
  · intro i hi
    refine ⟨c.symm i, ?_, Equiv.apply_symm_apply c i⟩
    apply (Equiv.Perm.apply_mem_support (f := c)).mp
    simpa only [Equiv.apply_symm_apply] using hi
  · intro i _
    rfl

def componentWeight (T : Profile ι) : PairComponent ι → ℝ
  | Sum.inl e => T e.1 e.2 ^ 2
  | Sum.inr c => ∏ i ∈ c.1.1.support, T i (c.2.1 i) * T (c.1.1 i) (c.2.1 i)

theorem componentWeight_nonneg (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j) (c : PairComponent ι) :
    0 ≤ componentWeight T c := by
  cases c with
  | inl e => exact sq_nonneg _
  | inr c => exact Finset.prod_nonneg (fun i _ => mul_nonneg (hT _ _) (hT _ _))

theorem occurring_component_weight (T : Profile ι) (p : Equiv.Perm ι × Equiv.Perm ι)
    (c : PairComponent ι) (hc : componentOccurs p c) :
    componentWeight T c = ∏ i ∈ componentRows c, (T i (p.1 i) * T i (p.2 i)) := by
  cases c with
  | inl e => simp only [componentWeight, componentRows, Finset.prod_singleton, hc.1, hc.2, pow_two]
  | inr c =>
    change (∏ i ∈ c.1.1.support, T i (c.2.1 i) * T (c.1.1 i) (c.2.1 i)) = _
    rw [Finset.prod_mul_distrib]
    change _ = ∏ i ∈ c.1.1.support, (T i (p.1 i) * T i (p.2 i))
    rw [Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_congr rfl (fun i hi => by rw [hc.2 i hi])
    · calc
        _ = ∏ i ∈ c.1.1.support, T (c.1.1 i) (p.2 (c.1.1 i)) :=
          Finset.prod_congr rfl (fun i hi => by rw [occurring_cycle_second_assignment p c hc i hi])
        _ = _ := prod_cycle_support_comp c.1.1 (fun i => T i (p.2 i))

theorem sum_cycle_column_weights (T : Profile ι) (c : Equiv.Perm ι) :
    (∑ g : CycleColumnPattern ι c, ∏ i ∈ c.support, T i (g.1 i) * T (c i) (g.1 i)) =
      ∏ i ∈ c.support, ∑ a, T i a * T (c i) a := by
  let e := cycleColumnPatternEquiv c
  calc
    _ = ∑ g : CycleColumnPattern ι c, ∏ i : c.support, T i.1 (g.1 i) * T (c i.1) (g.1 i) := by
      apply Finset.sum_congr rfl
      intro g _
      exact (Finset.prod_coe_sort c.support (fun i => T i (g.1 i) * T (c i) (g.1 i))).symm
    _ = ∑ f : c.support → ι, ∏ i : c.support, T i.1 (f i) * T (c i.1) (f i) :=
      e.sum_comp (fun f : c.support → ι => ∏ i : c.support, T i.1 (f i) * T (c i.1) (f i))
    _ = ∏ i : c.support, ∑ a, T i.1 a * T (c i.1) a := by
      have hh := Finset.prod_univ_sum (fun _ : c.support => (Finset.univ : Finset ι))
        (fun i a => T i.1 a * T (c i.1) a)
      simpa only [Fintype.piFinset_univ] using hh.symm
    _ = _ := Finset.prod_coe_sort c.support (fun i : ι => ∑ a : ι, T i a * T (c i) a)

theorem sum_alternating_component_weights (T : Profile ι) (c : {c : Equiv.Perm ι // c.IsCycle}) :
    (∑ g : CycleColumnPattern ι c.1, componentWeight T (Sum.inr ⟨c, g⟩)) =
      permutationActivity (alternatingRowKernel T) c.1.support c.1 := by
  rw [show (∑ g : CycleColumnPattern ι c.1, componentWeight T (Sum.inr ⟨c, g⟩)) =
      ∑ g : CycleColumnPattern ι c.1, ∏ i ∈ c.1.support, T i (g.1 i) * T (c.1 i) (g.1 i) from rfl,
    sum_cycle_column_weights]
  unfold permutationActivity
  apply Finset.prod_congr rfl
  intro i hi
  rw [alternatingRowKernel, if_neg (Equiv.Perm.mem_support.mp hi)]
  apply Finset.sum_congr rfl
  intro a _
  ring

end EllipticLaw.Section4
