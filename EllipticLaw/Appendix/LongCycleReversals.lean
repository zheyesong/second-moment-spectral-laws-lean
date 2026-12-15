module

public import EllipticLaw.Appendix.CycleReversal

/-!
# Appendix A.1: the independent orientation choices are the long cycles

Reversal changes an orientation precisely on cycles of length at least three.
Restricting to these cycles removes the ambiguity from transpositions.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def longCycleFactors (σ : Equiv.Perm ι) : Finset (Equiv.Perm ι) :=
  σ.cycleFactorsFinset.filter (fun c => 3 ≤ c.support.card)

theorem cycleOf_mem_longCycleFactors_iff (σ : Equiv.Perm ι) (i : ι) :
    σ.cycleOf i ∈ longCycleFactors σ ↔ σ (σ i) ≠ i := by
  classical
  constructor
  · intro h htwo
    obtain ⟨hc, hcard⟩ := Finset.mem_filter.mp h
    have hcycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hmove : σ i ≠ i := Equiv.Perm.mem_support.mp
      (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mp hc)
    have hcycleMove : σ.cycleOf i i ≠ i := by simpa only [Equiv.Perm.cycleOf_apply_self] using hmove
    have hcycleTwo : σ.cycleOf i (σ.cycleOf i i) = i := by
      rw [Equiv.Perm.cycleOf_apply_self, Equiv.Perm.cycleOf_apply_apply_self]
      exact htwo
    have heq := hcycle.eq_swap_of_apply_apply_eq_self hcycleMove hcycleTwo
    have hsize : (σ.cycleOf i).support.card = 2 := by
      rw [heq, Equiv.Perm.card_support_swap hcycleMove.symm]
    omega
  · intro htwo
    have hmove : σ i ≠ i := by intro h; exact htwo (by rw [h, h])
    have hcycle := σ.isCycle_cycleOf hmove
    refine Finset.mem_filter.mpr ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Equiv.Perm.mem_support.mpr hmove), ?_⟩
    have hsize := hcycle.two_le_card_support
    by_contra hn
    have heq : (σ.cycleOf i).support.card = 2 := by omega
    have hpow : (σ.cycleOf i) ^ 2 = 1 := by
      rw [← heq, ← hcycle.orderOf]
      exact pow_orderOf_eq_one _
    have happ := congrArg (fun p : Equiv.Perm ι => p i) hpow
    rw [Equiv.Perm.cycleOf_pow_apply_self, pow_two, Equiv.Perm.mul_apply] at happ
    exact htwo happ

theorem longCycle_vertex_forward_ne_backward (σ : Equiv.Perm ι)
    {c : Equiv.Perm ι} (hc : c ∈ longCycleFactors σ) {i : ι} (hi : i ∈ c.support) :
    σ i ≠ σ.symm i := by
  have hfactor := (Finset.mem_filter.mp hc).1
  have heq := (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hfactor i).mpr hi
  have hlong : σ.cycleOf i ∈ longCycleFactors σ := heq ▸ hc
  intro h
  have htwo : σ (σ i) = i := by rw [h, Equiv.apply_symm_apply]
  exact (cycleOf_mem_longCycleFactors_iff σ i).mp hlong htwo

theorem cycleReversal_injective_on_long (σ : Equiv.Perm ι) :
    Function.Injective (fun F : {F : Finset (Equiv.Perm ι) // F ⊆ longCycleFactors σ} =>
      cycleReversal σ F.1) := by
  classical
  intro F G h
  apply Subtype.ext
  ext c
  have hmem (A C : {F : Finset (Equiv.Perm ι) // F ⊆ longCycleFactors σ})
      (heq : cycleReversal σ A.1 = cycleReversal σ C.1) (hc : c ∈ A.1) : c ∈ C.1 := by
    have hlong := A.property hc
    have hcycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (Finset.mem_filter.mp hlong).1).1
    obtain ⟨i, hi⟩ := hcycle.nonempty_support
    have hci : σ.cycleOf i = c :=
      ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c
        (Finset.mem_filter.mp hlong).1 i).mpr hi).symm
    by_contra hn
    have happ := congrArg (fun p : Equiv.Perm ι => p i) heq
    simp only [cycleReversal_apply, hci, hc, hn, ite_true, ite_false] at happ
    exact longCycle_vertex_forward_ne_backward σ hlong hi happ.symm
  exact ⟨hmem F G h, hmem G F h.symm⟩

variable {n : ℕ}

theorem SupportCompatible.exists_cycleReversal
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (hout : ∀ i ∉ supportVertices B, π i = σ i) :
    ∃ F : Finset (Equiv.Perm (Fin n)), F ⊆ longCycleFactors σ ∧ cycleReversal σ F = π := by
  classical
  let F := (longCycleFactors σ).filter (fun c => ∃ i ∈ c.support, π i ≠ σ i)
  refine ⟨F, Finset.filter_subset _ _, ?_⟩
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ supportVertices B
  · by_cases hf : π i = σ i
    · have hn : σ.cycleOf i ∉ F := by
        intro hc
        obtain ⟨j, hj, hdiff⟩ := (Finset.mem_filter.mp hc).2
        have hsame := (Equiv.Perm.mem_support_cycleOf_iff.mp hj).1
        exact hdiff (hσ.forward_on_sameCycle hπ i hi hf j hsame)
      rw [cycleReversal_apply, ite_eq_right hn]
      exact hf.symm
    · have hb : π i = σ.symm i := (hσ.apply_eq_forward_or_backward hπ i hi).resolve_left hf
      have htwo : σ (σ i) ≠ i := by
        intro h
        have hback : σ.symm i = σ i := (σ.eq_symm_apply.mpr h).symm
        exact hf (hb.trans hback)
      have hlong := (cycleOf_mem_longCycleFactors_iff σ i).mpr htwo
      have hmove : σ i ≠ i := by intro h; exact htwo (by rw [h, h])
      have hself : i ∈ (σ.cycleOf i).support := by
        rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
        exact hmove
      have hc : σ.cycleOf i ∈ F := Finset.mem_filter.mpr ⟨hlong, i, hself, hf⟩
      rw [cycleReversal_apply, ite_eq_left hc]
      exact hb.symm
  · rw [cycleReversal_eq_on_involution_vertex σ F i (hσ.involutive_on_complement i hi)]
    exact (hout i hi).symm

theorem SupportCompatible.sign_eq_of_same_inactive
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (hout : ∀ i ∉ supportVertices B, π i = σ i) : Equiv.Perm.sign π = Equiv.Perm.sign σ := by
  obtain ⟨F, _, hF⟩ := hσ.exists_cycleReversal hπ hout
  rw [← hF, cycleReversal_sign]

end EllipticLaw
