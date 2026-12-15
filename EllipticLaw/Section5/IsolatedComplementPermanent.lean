module

public import EllipticLaw.Section5.LayerBlockPermanent
public import EllipticLaw.Appendix.SupportedPermutations

/-! # Factoring isolated diagonal vertices out of a permanent -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_over_supported_permutations (I : Finset ι) (f : Equiv.Perm ι → ℝ)
    (hZero : ∀ π, ¬SupportedOn I π → f π = 0) :
    (∑ π : Equiv.Perm ι, f π) = ∑ π : SupportedPermutation I, f π.val := by
  classical
  calc
    _ = ∑ π ∈ Finset.univ.filter (SupportedOn I), f π := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro π _ hπ
      exact hZero π (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hπ)
    _ = _ := Finset.sum_subtype _ (by intro π; simp only [Finset.mem_filter,
      Finset.mem_univ, true_and]) f

theorem permanent_isolated_complement (A : Profile ι) (I : Finset ι)
    (hZero : ∀ i ∉ I, ∀ j, j ≠ i → A j i = 0) :
    Matrix.permanent A = Matrix.permanent (fun i j : ↥I => A i.val j.val) *
      ∏ i ∈ Iᶜ, A i i := by
  classical
  unfold Matrix.permanent
  rw [sum_over_supported_permutations I]
  · calc
      _ = ∑ π : SupportedPermutation I,
          permutationActivity A I π.val * ∏ i ∈ Iᶜ, A i i := by
        apply Finset.sum_congr rfl
        intro π _
        rw [← Finset.prod_mul_prod_compl I (fun i => A (π.val i) i)]
        congr 1
        exact Finset.prod_congr rfl (fun i hi => by rw [π.property i (Finset.mem_compl.mp hi)])
      _ = (∑ π : SupportedPermutation I, permutationActivity A I π.val) *
          ∏ i ∈ Iᶜ, A i i := (Finset.sum_mul _ _ _).symm
      _ = _ := by
        congr 1
        simp_rw [permutationActivity_as_induced]
        exact Fintype.sum_equiv (supportedPermutationEquiv I) _ _ (fun _ => rfl)
  · intro π hπ
    unfold SupportedOn at hπ
    push_neg at hπ
    obtain ⟨i, hi, hMove⟩ := hπ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hZero i hi (π i) hMove)

end EllipticLaw.Section5
