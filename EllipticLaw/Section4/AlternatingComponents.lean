module

public import EllipticLaw.Section4.FiniteMarkedEvents
public import EllipticLaw.Appendix.CycleCounts

/-! # Actual components of two permutations

Column patterns are normalized to the identity outside their cycle support.
Patterns that repeat columns never occur in a permutation, but retaining them
in the ambient finite space makes the later column summation simpler.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

abbrev CycleColumnPattern (c : Equiv.Perm ι) :=
  {g : ι → ι // ∀ i, i ∉ c.support → g i = i}

instance cyclicPermutation_fintype : Fintype {c : Equiv.Perm ι // c.IsCycle} := Fintype.ofFinite _

instance cycleColumnPattern_fintype (c : Equiv.Perm ι) : Fintype (CycleColumnPattern ι c) := Fintype.ofFinite _

abbrev AlternatingComponent :=
  (c : {c : Equiv.Perm ι // c.IsCycle}) × CycleColumnPattern ι c.1

abbrev PairComponent := (ι × ι) ⊕ AlternatingComponent ι

variable {ι}

def componentRows : PairComponent ι → Finset ι
  | Sum.inl e => {e.1}
  | Sum.inr c => c.1.1.support

def componentOccurs (p : Equiv.Perm ι × Equiv.Perm ι) : PairComponent ι → Prop
  | Sum.inl e => p.1 e.1 = e.2 ∧ p.2 e.1 = e.2
  | Sum.inr c => c.1.1 ∈ (p.2⁻¹ * p.1).cycleFactorsFinset ∧
      ∀ i ∈ c.1.1.support, c.2.1 i = p.1 i

def pairComponents (p : Equiv.Perm ι × Equiv.Perm ι) : Finset (PairComponent ι) := by
  classical
  exact Finset.univ.filter (componentOccurs p)

theorem mem_pairComponents (p : Equiv.Perm ι × Equiv.Perm ι) (c : PairComponent ι) :
    c ∈ pairComponents p ↔ componentOccurs p c := by classical simp [pairComponents]

theorem occurring_cycle_second_assignment (p : Equiv.Perm ι × Equiv.Perm ι)
    (c : AlternatingComponent ι) (hc : componentOccurs p (Sum.inr c))
    (i : ι) (hi : i ∈ c.1.1.support) : p.2 (c.1.1 i) = c.2.1 i := by
  have hh := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc.1).2 i hi
  rw [hh, Equiv.Perm.mul_apply]
  change p.2 (p.2.symm (p.1 i)) = c.2.1 i
  rw [Equiv.apply_symm_apply]
  exact (hc.2 i hi).symm

theorem occurring_cycle_column_unique (p : Equiv.Perm ι × Equiv.Perm ι)
    (c d : AlternatingComponent ι) (hc : componentOccurs p (Sum.inr c))
    (hd : componentOccurs p (Sum.inr d)) (he : c.1.1 = d.1.1) : c = d := by
  rcases c with ⟨c, g⟩
  rcases d with ⟨d, h⟩
  have hcd : c = d := Subtype.ext he
  subst d
  congr 1
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ c.1.support
  · exact (hc.2 i hi).trans (hd.2 i hi).symm
  · exact (g.2 i hi).trans (h.2 i hi).symm

theorem component_assignment_determined (p q : Equiv.Perm ι × Equiv.Perm ι)
    (c : PairComponent ι) (hp : componentOccurs p c) (hq : componentOccurs q c) :
    ∀ i ∈ componentRows c, p.1 i = q.1 i ∧ p.2 i = q.2 i := by
  cases c with
  | inl e =>
    intro i hi
    have he : i = e.1 := Finset.mem_singleton.mp hi
    subst i
    exact ⟨hp.1.trans hq.1.symm, hp.2.trans hq.2.symm⟩
  | inr c =>
    intro i hi
    change i ∈ c.1.1.support at hi
    have hci : c.1.1⁻¹ i ∈ c.1.1.support := by
      have hi' : i ∈ (c.1.1⁻¹).support := by simpa only [Equiv.Perm.support_inv] using hi
      simpa only [Equiv.Perm.support_inv] using (Equiv.Perm.apply_mem_support (f := c.1.1⁻¹)).mpr hi'
    refine ⟨(hp.2 i hi).symm.trans (hq.2 i hi), ?_⟩
    have ha := occurring_cycle_second_assignment p c hp _ hci
    have hb := occurring_cycle_second_assignment q c hq _ hci
    have hab := ha.trans hb.symm
    change p.2 (c.1.1 (c.1.1.symm i)) = q.2 (c.1.1 (c.1.1.symm i)) at hab
    simpa only [Equiv.apply_symm_apply] using hab

theorem pairComponents_pairwise_disjoint (p : Equiv.Perm ι × Equiv.Perm ι) :
    (pairComponents p : Set (PairComponent ι)).Pairwise
      (fun c d => Disjoint (componentRows c) (componentRows d)) := by
  intro c hc d hd hcd
  have hcp := (mem_pairComponents p c).mp hc
  have hdp := (mem_pairComponents p d).mp hd
  cases c with
  | inl e =>
    cases d with
    | inl f =>
      apply Finset.disjoint_left.mpr
      intro i hie hif
      have hei : i = e.1 := Finset.mem_singleton.mp hie
      have hfi : i = f.1 := Finset.mem_singleton.mp hif
      have hrow : e.1 = f.1 := hei.symm.trans hfi
      have hcol : e.2 = f.2 := hcp.1.symm.trans (hrow ▸ hdp.1)
      exact hcd (congrArg Sum.inl (Prod.ext hrow hcol))
    | inr d =>
      apply Finset.disjoint_left.mpr
      intro i hie hid
      have hei : i = e.1 := Finset.mem_singleton.mp hie
      subst i
      have ha := occurring_cycle_second_assignment p d hdp e.1 hid
      have hb : p.2 (d.1.1 e.1) = p.2 e.1 := ha.trans ((hdp.2 e.1 hid).trans (hcp.1.trans hcp.2.symm))
      exact (Equiv.Perm.mem_support.mp hid) (p.2.injective hb)
  | inr c =>
    cases d with
    | inl e =>
      apply Finset.disjoint_left.mpr
      intro i hic hie
      have hei : i = e.1 := Finset.mem_singleton.mp hie
      subst i
      have ha := occurring_cycle_second_assignment p c hcp e.1 hic
      have hb : p.2 (c.1.1 e.1) = p.2 e.1 := ha.trans ((hcp.2 e.1 hic).trans (hdp.1.trans hdp.2.symm))
      exact (Equiv.Perm.mem_support.mp hic) (p.2.injective hb)
    | inr d =>
      have hne : c.1.1 ≠ d.1.1 := by
        intro he
        exact hcd (congrArg Sum.inr (occurring_cycle_column_unique p c d hcp hdp he))
      exact Equiv.Perm.disjoint_iff_disjoint_support.mp
        ((p.2⁻¹ * p.1).cycleFactorsFinset_pairwise_disjoint hcp.1 hdp.1 hne)

end EllipticLaw.Section4
