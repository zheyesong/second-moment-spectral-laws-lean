module

public import EllipticLaw.Appendix.LongCycleReversals

/-!
# Appendix A.1: cycle factors under reversal

Reversing selected cycles replaces exactly those cycle factors by their
inverses. Their vertex supports and lengths are unchanged.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def reversedCycleFactor (F : Finset (Equiv.Perm ι)) (c : Equiv.Perm ι) : Equiv.Perm ι :=
  if c ∈ F then c⁻¹ else c

theorem reversedCycleFactor_support (F : Finset (Equiv.Perm ι)) (c : Equiv.Perm ι) :
    (reversedCycleFactor F c).support = c.support := by
  unfold reversedCycleFactor
  split_ifs <;> simp

theorem cycleFactor_inverse_apply {σ c : Equiv.Perm ι}
    (hc : c ∈ σ.cycleFactorsFinset) {i : ι} (hi : i ∈ c.support) : c.symm i = σ.symm i := by
  have heq := (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc i).mpr hi
  change c⁻¹ i = σ⁻¹ i
  rw [heq, Equiv.Perm.cycleOf_inv, Equiv.Perm.cycleOf_apply_self]

theorem reversedCycleFactor_mem {σ c : Equiv.Perm ι} (hc : c ∈ σ.cycleFactorsFinset)
    (F : Finset (Equiv.Perm ι)) :
    reversedCycleFactor F c ∈ (cycleReversal σ F).cycleFactorsFinset := by
  have hcycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  apply Equiv.Perm.mem_cycleFactorsFinset_iff.mpr
  constructor
  · unfold reversedCycleFactor
    split_ifs
    · exact hcycle.inv
    · exact hcycle
  · intro i hi
    rw [reversedCycleFactor_support] at hi
    have hci : σ.cycleOf i = c :=
      ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc i).mpr hi).symm
    rw [cycleReversal_apply, hci]
    unfold reversedCycleFactor
    split_ifs
    · exact cycleFactor_inverse_apply hc hi
    · exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 i hi

theorem reversedCycleFactor_injective_on_factors (σ : Equiv.Perm ι)
    (F : Finset (Equiv.Perm ι)) : Set.InjOn (reversedCycleFactor F) σ.cycleFactorsFinset := by
  intro c hc d hd heq
  have hcycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  obtain ⟨i, hi⟩ := hcycle.nonempty_support
  have hsupport : c.support = d.support := by
    have h := congrArg Equiv.Perm.support heq
    simpa only [reversedCycleFactor_support] using h
  have hdi : i ∈ d.support := hsupport ▸ hi
  exact ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc i).mpr hi).trans
    ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ d hd i).mpr hdi).symm

theorem cycleFactors_cycleReversal (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι)) :
    (cycleReversal σ F).cycleFactorsFinset = σ.cycleFactorsFinset.image (reversedCycleFactor F) := by
  classical
  ext p
  constructor
  · intro hp
    have hpcycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp).1
    obtain ⟨i, hi⟩ := hpcycle.nonempty_support
    have hmove : σ i ≠ i := by
      have hrmove := Equiv.Perm.mem_support.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hp hi)
      exact fun h => hrmove ((cycleReversal_fixed_iff σ F i).mpr h)
    let c := σ.cycleOf i
    have hc : c ∈ σ.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hmove)
    have hci : i ∈ c.support := by
      rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
      exact hmove
    have hr := reversedCycleFactor_mem hc F
    have hri : i ∈ (reversedCycleFactor F c).support := by rwa [reversedCycleFactor_support]
    have heq : reversedCycleFactor F c = p :=
      ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hr i).mpr hri).trans
        ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hp i).mpr hi).symm
    exact Finset.mem_image.mpr ⟨c, hc, heq⟩
  · rintro h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
    exact reversedCycleFactor_mem hc F

theorem longCycles_cycleReversal (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι)) :
    longCycleFactors (cycleReversal σ F) = (longCycleFactors σ).image (reversedCycleFactor F) := by
  classical
  ext p
  simp only [longCycleFactors, Finset.mem_filter, cycleFactors_cycleReversal, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hcard⟩
    exact ⟨c, ⟨hc, by simpa only [reversedCycleFactor_support] using hcard⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hcard⟩, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, by simpa only [reversedCycleFactor_support] using hcard⟩

end EllipticLaw
