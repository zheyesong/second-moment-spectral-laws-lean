module

public import EllipticLaw.Section4.AlternatingComponents

/-! # Permutations choosing between two matchings are constant on cycles -/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def IsCycleChoice (ρ f : Equiv.Perm ι) : Prop := ∀ i, f i = i ∨ f i = ρ i

theorem cycleChoice_factors_subset {ρ f : Equiv.Perm ι} (hf : IsCycleChoice ρ f) :
    f.cycleFactorsFinset ⊆ ρ.cycleFactorsFinset := by
  intro c hc
  obtain ⟨hcyc, hcf⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
  apply Equiv.Perm.mem_cycleFactorsFinset_iff.mpr
  refine ⟨hcyc, ?_⟩
  intro i hi
  have hm : c i ≠ i := Equiv.Perm.mem_support.mp hi
  obtain h | h := hf i
  · exact False.elim (hm ((hcf i hi).trans h))
  · exact (hcf i hi).trans h

theorem cycleFactors_eq_of_common_support (ρ : Equiv.Perm ι) {c d : Equiv.Perm ι}
    (hc : c ∈ ρ.cycleFactorsFinset) (hd : d ∈ ρ.cycleFactorsFinset)
    {i : ι} (hic : i ∈ c.support) (hid : i ∈ d.support) : c = d := by
  by_contra hne
  have hh := Equiv.Perm.disjoint_iff_disjoint_support.mp
    (ρ.cycleFactorsFinset_pairwise_disjoint hc hd hne)
  exact Finset.disjoint_left.mp hh hic hid

theorem cycleChoice_apply_on_factor {ρ f c : Equiv.Perm ι} (hf : IsCycleChoice ρ f)
    (hc : c ∈ ρ.cycleFactorsFinset) {i : ι} (hi : i ∈ c.support) :
    f i = if c ∈ f.cycleFactorsFinset then ρ i else i := by
  classical
  by_cases hcf : c ∈ f.cycleFactorsFinset
  · rw [if_pos hcf]
    exact ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcf).2 i hi).symm.trans
      ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 i hi)
  · rw [if_neg hcf]
    by_contra hm
    have hdi : i ∈ (f.cycleOf i).support := by
      apply Equiv.Perm.mem_support.mpr
      simpa only [Equiv.Perm.cycleOf_apply_self] using hm
    have hd : f.cycleOf i ∈ f.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hm)
    have hcd := cycleFactors_eq_of_common_support ρ hc (cycleChoice_factors_subset hf hd) hi hdi
    exact hcf (hcd.symm ▸ hd)

theorem relativePermutation_isCycleChoice (π σ f : Equiv.Perm ι)
    (hf : ∀ i, f i = π i ∨ f i = σ i) : IsCycleChoice (σ⁻¹ * π) (σ⁻¹ * f) := by
  intro i
  change σ.symm (f i) = i ∨ σ.symm (f i) = σ.symm (π i)
  obtain h | h := hf i
  · exact Or.inr (congrArg σ.symm h)
  · exact Or.inl ((congrArg σ.symm h).trans (Equiv.symm_apply_apply σ i))

theorem relativePermutation_cycle_member_iff (π σ f : Equiv.Perm ι)
    (hf : ∀ i, f i = π i ∨ f i = σ i) {c : Equiv.Perm ι}
    (hc : c ∈ (σ⁻¹ * π).cycleFactorsFinset) {i : ι} (hi : i ∈ c.support) :
    c ∈ (σ⁻¹ * f).cycleFactorsFinset ↔ f i = π i := by
  classical
  have hρ : (σ⁻¹ * π) i ≠ i := by
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 i hi]
    exact Equiv.Perm.mem_support.mp hi
  have he := cycleChoice_apply_on_factor (relativePermutation_isCycleChoice π σ f hf) hc hi
  have htest : f i = π i ↔ (σ⁻¹ * f) i = (σ⁻¹ * π) i := by
    change f i = π i ↔ σ.symm (f i) = σ.symm (π i)
    exact σ.symm.injective.eq_iff.symm
  rw [htest, he]
  by_cases hm : c ∈ (σ⁻¹ * f).cycleFactorsFinset
  · simp only [hm, ite_true, iff_self, eq_self_iff_true]
  · simp only [hm, ite_false, Ne.symm hρ, iff_false, not_false_eq_true]

end EllipticLaw.Section4
