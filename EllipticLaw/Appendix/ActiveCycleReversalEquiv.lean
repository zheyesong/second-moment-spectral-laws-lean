module

public import EllipticLaw.Appendix.LongCycleReversals

/-!
# Appendix A.1: parameterizing a support class by cycle reversals

After choosing one active orientation, every other orientation is obtained by
reversing a unique subset of its cycles of length at least three.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev LongCycleChoice (σ : Equiv.Perm ι) :=
  {F : Finset (Equiv.Perm ι) // F ⊆ longCycleFactors σ}

noncomputable instance longCycleChoiceFintype (σ : Equiv.Perm ι) : Fintype (LongCycleChoice σ) :=
  Fintype.ofFinite _

def longCycleChoiceEquivFinset (σ : Equiv.Perm ι) :
    LongCycleChoice σ ≃ Finset {c // c ∈ longCycleFactors σ} :=
  (Equiv.finsetSubtypeComm (fun c => c ∈ longCycleFactors σ)).symm

theorem longCycleChoice_card (σ : Equiv.Perm ι) :
    Fintype.card (LongCycleChoice σ) = 2 ^ (longCycleFactors σ).card := by
  classical
  rw [Fintype.card_congr (longCycleChoiceEquivFinset σ), Fintype.card_finset, Fintype.card_coe]

theorem mem_longCycleChoice_of_finset (σ : Equiv.Perm ι)
    (F : Finset {c // c ∈ longCycleFactors σ}) (c : Equiv.Perm ι)
    (hc : c ∈ longCycleFactors σ) :
    c ∈ ((longCycleChoiceEquivFinset σ).symm F).1 ↔ (⟨c, hc⟩ : {c // c ∈ longCycleFactors σ}) ∈ F := by
  change c ∈ F.map ⟨(fun a : {c // c ∈ longCycleFactors σ} => a.val), Subtype.val_injective⟩ ↔ _
  constructor
  · rintro h
    obtain ⟨d, hd, heq⟩ := Finset.mem_map.mp h
    exact (Subtype.ext heq : d = ⟨c, hc⟩) ▸ hd
  · intro h
    exact Finset.mem_map.mpr ⟨⟨c, hc⟩, h, rfl⟩

variable {n : ℕ}

abbrev activeExtension {B : Finset (MatrixBlockIndex n)} (ρ : ActiveCyclePermutation B) :
    Equiv.Perm (Fin n) := ρ.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B))

theorem activeExtension_outside {B : Finset (MatrixBlockIndex n)} (ρ : ActiveCyclePermutation B)
    (i : Fin n) (hi : i ∉ supportVertices B) : activeExtension ρ i = i :=
  subtypeCongr_identity_on_complement (supportVertices B) ρ.1 i hi

theorem SupportCompatible.erased_eq_of_inactive_fixed
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hout : ∀ i ∉ supportVertices B, σ i = i) :
    hσ.activePermutation.subtypeCongr (1 : Equiv.Perm (InactiveVertices B)) = σ := by
  have hc : hσ.complementPermutation = 1 := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact hout i i.property
  rw [← hc]
  exact hσ.permutation_eq_subtypeCongr

def reverseActiveCycles {B : Finset (MatrixBlockIndex n)} (ρ : ActiveCyclePermutation B)
    (F : LongCycleChoice (activeExtension ρ)) : ActiveCyclePermutation B := by
  have h := ρ.property.cycleReversal_compatible F.1
  exact ⟨h.activePermutation, h.erase_inactive⟩

theorem activeExtension_reverseActiveCycles {B : Finset (MatrixBlockIndex n)}
    (ρ : ActiveCyclePermutation B) (F : LongCycleChoice (activeExtension ρ)) :
    activeExtension (reverseActiveCycles ρ F) = cycleReversal (activeExtension ρ) F.1 := by
  apply (ρ.property.cycleReversal_compatible F.1).erased_eq_of_inactive_fixed
  intro i hi
  exact (cycleReversal_fixed_iff _ _ i).mpr (activeExtension_outside ρ i hi)

theorem reverseActiveCycles_injective {B : Finset (MatrixBlockIndex n)}
    (ρ : ActiveCyclePermutation B) : Function.Injective (reverseActiveCycles ρ) := by
  intro F G h
  apply cycleReversal_injective_on_long (activeExtension ρ)
  calc
    _ = activeExtension (reverseActiveCycles ρ F) := (activeExtension_reverseActiveCycles ρ F).symm
    _ = activeExtension (reverseActiveCycles ρ G) := congrArg activeExtension h
    _ = _ := activeExtension_reverseActiveCycles ρ G

theorem reverseActiveCycles_surjective {B : Finset (MatrixBlockIndex n)}
    (ρ : ActiveCyclePermutation B) : Function.Surjective (reverseActiveCycles ρ) := by
  intro η
  obtain ⟨F, hF, heq⟩ := ρ.property.exists_cycleReversal η.property
    (fun i hi => (activeExtension_outside η i hi).trans (activeExtension_outside ρ i hi).symm)
  refine ⟨⟨F, hF⟩, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change cycleReversal (activeExtension ρ) F i = (η.1 i).val
  rw [heq, Equiv.Perm.subtypeCongr.left_apply_subtype]

def activeCycleReversalEquiv {B : Finset (MatrixBlockIndex n)} (ρ : ActiveCyclePermutation B) :
    LongCycleChoice (activeExtension ρ) ≃ ActiveCyclePermutation B :=
  Equiv.ofBijective (reverseActiveCycles ρ)
    ⟨reverseActiveCycles_injective ρ, reverseActiveCycles_surjective ρ⟩

def activeOrientationEquiv {B : Finset (MatrixBlockIndex n)} (ρ : ActiveCyclePermutation B) :
    Finset {c // c ∈ longCycleFactors (activeExtension ρ)} ≃ ActiveCyclePermutation B :=
  (longCycleChoiceEquivFinset (activeExtension ρ)).symm.trans (activeCycleReversalEquiv ρ)

theorem activeExtension_activeOrientationEquiv {B : Finset (MatrixBlockIndex n)}
    (ρ : ActiveCyclePermutation B) (F : Finset {c // c ∈ longCycleFactors (activeExtension ρ)}) :
    activeExtension (activeOrientationEquiv ρ F) = cycleReversal (activeExtension ρ)
      ((longCycleChoiceEquivFinset (activeExtension ρ)).symm F).1 :=
  activeExtension_reverseActiveCycles ρ _

theorem activeCyclePermutation_card {B : Finset (MatrixBlockIndex n)} (ρ : ActiveCyclePermutation B) :
    Fintype.card (ActiveCyclePermutation B) = 2 ^ (longCycleFactors (activeExtension ρ)).card := by
  rw [← Fintype.card_congr (activeCycleReversalEquiv ρ), longCycleChoice_card]

theorem activeExtension_sign {B : Finset (MatrixBlockIndex n)} (ρ : ActiveCyclePermutation B) :
    Equiv.Perm.sign (activeExtension ρ) = Equiv.Perm.sign ρ.1 := by
  have h := ρ.property.sign_decomposition
  rw [activePermutation_of_subtypeCongr B ρ.1 1 ρ.property,
    complementPermutation_of_subtypeCongr B ρ.1 1 ρ.property, map_one, mul_one] at h
  exact h

theorem activeCyclePermutation_sign_eq {B : Finset (MatrixBlockIndex n)}
    (ρ η : ActiveCyclePermutation B) : Equiv.Perm.sign ρ.1 = Equiv.Perm.sign η.1 := by
  have h := η.property.sign_eq_of_same_inactive ρ.property
    (fun i hi => (activeExtension_outside ρ i hi).trans (activeExtension_outside η i hi).symm)
  rw [activeExtension_sign, activeExtension_sign] at h
  exact h

end EllipticLaw
