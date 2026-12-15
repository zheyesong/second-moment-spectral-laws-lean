module

public import EllipticLaw.Basic

/-!
# Appendix A.1: permutations supported on a vertex subset

Extending induced permutations by the identity allows cycle factors to be
compared on one fixed ambient finite set.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def SupportedOn (I : Finset ι) (σ : Equiv.Perm ι) : Prop := ∀ i ∉ I, σ i = i

abbrev SupportedPermutation (I : Finset ι) := {σ : Equiv.Perm ι // SupportedOn I σ}

noncomputable instance supportedPermutationFintype (I : Finset ι) : Fintype (SupportedPermutation I) :=
  Fintype.ofFinite _

theorem supportedOn_iff_support_subset (I : Finset ι) (σ : Equiv.Perm ι) :
    SupportedOn I σ ↔ σ.support ⊆ I := by
  constructor
  · intro h i hi
    by_contra hn
    exact (Equiv.Perm.mem_support.mp hi) (h i hn)
  · intro h i hi
    by_contra hn
    exact hi (h (Equiv.Perm.mem_support.mpr hn))

omit [Fintype ι] in
theorem SupportedOn.mem_iff {I : Finset ι} {σ : Equiv.Perm ι} (hσ : SupportedOn I σ) (i : ι) :
    σ i ∈ I ↔ i ∈ I := by
  constructor
  · intro hsi
    by_contra hi
    exact hi ((hσ i hi) ▸ hsi)
  · intro hi
    by_contra hsi
    have heq : σ i = i := σ.injective (hσ (σ i) hsi)
    exact hsi (heq.symm ▸ hi)

theorem SupportedOn.disjoint {I J : Finset ι} {σ π : Equiv.Perm ι}
    (hσ : SupportedOn I σ) (hπ : SupportedOn J π) (hIJ : Disjoint I J) : Equiv.Perm.Disjoint σ π := by
  rw [Equiv.Perm.disjoint_iff_disjoint_support]
  exact hIJ.mono ((supportedOn_iff_support_subset I σ).mp hσ)
    ((supportedOn_iff_support_subset J π).mp hπ)

def supportedPermutationEquiv (I : Finset ι) : SupportedPermutation I ≃ Equiv.Perm {i // i ∈ I} where
  toFun σ := σ.1.subtypePerm σ.property.mem_iff
  invFun π := ⟨π.subtypeCongr (1 : Equiv.Perm {i // i ∉ I}), by
    intro i hi
    rw [Equiv.Perm.subtypeCongr.right_apply _ _ hi]
    rfl⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ I
    · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hi]
      rfl
    · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hi]
      exact (σ.property i hi).symm
  right_inv π := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact Equiv.Perm.subtypeCongr.left_apply_subtype π 1 i

omit [Fintype ι] in
theorem supportedPermutationEquiv_symm_val (I : Finset ι) (π : Equiv.Perm {i // i ∈ I}) :
    ((supportedPermutationEquiv I).symm π).1 = π.subtypeCongr (1 : Equiv.Perm {i // i ∉ I}) := rfl

def permutationActivity (S : Profile ι) (I : Finset ι) (σ : Equiv.Perm ι) : ℝ :=
  ∏ i ∈ I, S (σ i) i

omit [Fintype ι] in
theorem permutationActivity_as_induced (S : Profile ι) (I : Finset ι) (σ : SupportedPermutation I) :
    permutationActivity S I σ.1 = ∏ i : {i // i ∈ I}, S (supportedPermutationEquiv I σ i) i :=
  Finset.prod_subtype I (fun _ => Iff.rfl) (fun i => S (σ.1 i) i)

omit [Fintype ι] [DecidableEq ι] in
theorem permutationActivity_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (I : Finset ι) (σ : Equiv.Perm ι) : 0 ≤ permutationActivity S I σ :=
  Finset.prod_nonneg (fun i _ => hS (σ i) i)

noncomputable instance supportedPermutationEmptyUnique : Unique (SupportedPermutation (∅ : Finset ι)) where
  default := ⟨1, fun _ _ => rfl⟩
  uniq σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact σ.property i (Finset.notMem_empty i)

end EllipticLaw
