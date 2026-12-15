module

public import EllipticLaw.Section5.LayerPermutations
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-! # Exact permanent factorization for matrices supported on permuted square blocks -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ β R : Type*} [CommSemiring R]

theorem permanent_eq_row_permutation_sum [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    Matrix.permanent A = ∑ π : Equiv.Perm ι, ∏ i, A i (π i) := by
  simpa only [Matrix.permanent, Matrix.transpose_apply] using (Matrix.permanent_transpose A).symm

theorem sum_over_layer_permutations [Fintype ι] [DecidableEq ι] (layer : ι → κ) (σ : Equiv.Perm κ)
    (f : Equiv.Perm ι → R)
    (hZero : ∀ π, (¬∀ i, layer (π i) = σ (layer i)) → f π = 0) :
    (∑ π : Equiv.Perm ι, f π) = ∑ π : LayerRespectingPermutation layer σ, f π.val := by
  classical
  let p : Equiv.Perm ι → Prop := fun π => ∀ i, layer (π i) = σ (layer i)
  calc
    _ = ∑ π ∈ Finset.univ.filter p, f π := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro π _ hπ
      exact hZero π (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, p] using hπ)
    _ = _ := Finset.sum_subtype _ (by intro π; simp only [Finset.mem_filter,
      Finset.mem_univ, true_and, p]) f

section
variable [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]

def layerBlockMatrix (σ : Equiv.Perm κ) (B : κ → Matrix β β R) : Matrix (κ × β) (κ × β) R :=
  fun i j => if j.1 = σ i.1 then B i.1 i.2 j.2 else 0

theorem layerBlockMatrix_bad_permutation_product (σ : Equiv.Perm κ) (B : κ → Matrix β β R)
    (π : Equiv.Perm (κ × β)) (hπ : ¬∀ i, (π i).1 = σ i.1) :
    (∏ i, layerBlockMatrix σ B i (π i)) = 0 := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp hπ
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem permanent_layerBlockMatrix (σ : Equiv.Perm κ) (B : κ → Matrix β β R) :
    Matrix.permanent (layerBlockMatrix σ B) = ∏ k, Matrix.permanent (B k) := by
  classical
  rw [permanent_eq_row_permutation_sum,
    sum_over_layer_permutations Prod.fst σ _ (layerBlockMatrix_bad_permutation_product σ B)]
  have hTerm (π : LayerRespectingPermutation (Prod.fst : κ × β → κ) σ) :
      (∏ i, layerBlockMatrix σ B i (π.val i)) =
        ∏ k, ∏ b, B k b ((layerPermutationFiber σ π k) b) := by
    simp only [layerBlockMatrix, π.property, if_true, Fintype.prod_prod_type]
    rfl
  simp_rw [hTerm]
  calc
    _ = ∑ F : κ → Equiv.Perm β, ∏ k, ∏ b, B k b (F k b) :=
      Fintype.sum_equiv (layerPermutationEquiv σ) _ _ (fun _ => rfl)
    _ = ∏ k, ∑ π : Equiv.Perm β, ∏ b, B k b (π b) :=
      (Fintype.prod_sum (fun k (π : Equiv.Perm β) => ∏ b, B k b (π b))).symm
    _ = _ := Finset.prod_congr rfl (fun k _ => (permanent_eq_row_permutation_sum (B k)).symm)

end
end EllipticLaw.Section5
