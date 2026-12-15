module

public import EllipticLaw.Appendix.ActiveMeanFactors

/-!
# Appendix A.1: collecting the unused transpositions

The active random polynomial depends only on the active permutation. The
complementary involution can therefore be summed independently, giving the
matching polynomial of the unused vertices.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

variable {n : ℕ}

theorem matrixBlockFactor_eq_on_support (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (z : ℂ) (σ π : Equiv.Perm (Fin n))
    (B : Finset (MatrixBlockIndex n))
    (h : ∀ i ∈ supportVertices B, σ i = π i)
    (b : MatrixBlockIndex n) (hb : b ∈ B) :
    matrixBlockFactor P D S z σ b = matrixBlockFactor P D S z π b := by
  cases b with
  | inl i =>
    change diagonalFactor D (S i i) z (decide (σ i = i)) =
      diagonalFactor D (S i i) z (decide (π i = i))
    rw [h i (diagonal_mem_supportVertices hb)]
  | inr e =>
    change pairFactor P (S e.1.1 e.1.2) (decide (σ e.1.2 = e.1.1))
      (decide (σ e.1.1 = e.1.2)) =
      pairFactor P (S e.1.1 e.1.2) (decide (π e.1.2 = e.1.1))
        (decide (π e.1.1 = e.1.2))
    rw [h _ (pair_fst_mem_supportVertices hb), h _ (pair_snd_mem_supportVertices hb)]

theorem activeBlockTensor_eq_of_agree (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (z : ℂ) (σ π : Equiv.Perm (Fin n))
    (B : Finset (MatrixBlockIndex n))
    (h : ∀ i ∈ supportVertices B, σ i = π i)
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
    activeBlockTensor (matrixBlockMeasure P D n) (matrixBlockFactor P D S z σ) B x =
      activeBlockTensor (matrixBlockMeasure P D n) (matrixBlockFactor P D S z π) B x := by
  unfold activeBlockTensor
  apply Finset.prod_congr rfl
  intro b hb
  rw [matrixBlockFactor_eq_on_support P D S z σ π B h b hb]

/-- Centering removes every occurrence of the spectral parameter from an
active factor, including active diagonal labels. -/
theorem activeBlockTensor_parameter_independent (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (z w : ℂ)
    (σ : Equiv.Perm (Fin n)) (B : Finset (MatrixBlockIndex n))
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
    activeBlockTensor (matrixBlockMeasure P D n) (matrixBlockFactor P D S z σ) B x =
      activeBlockTensor (matrixBlockMeasure P D n) (matrixBlockFactor P D S w σ) B x := by
  unfold activeBlockTensor
  apply Finset.prod_congr rfl
  intro b _
  cases b with
  | inl i =>
    change diagonalFactor D (S i i) z _ (x (Sum.inl i)) -
        (∫ y, diagonalFactor D (S i i) z _ y ∂D.law) =
      diagonalFactor D (S i i) w _ (x (Sum.inl i)) -
        (∫ y, diagonalFactor D (S i i) w _ y ∂D.law)
    rw [centered_diagonalFactor, centered_diagonalFactor]
  | inr e => rfl

def activeCyclePolynomial (P : PairLaw) (D : DiagonalLaw) (S : Profile (Fin n))
    (B : Finset (MatrixBlockIndex n))
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) : ℂ :=
  ∑ ρ : ActiveCyclePermutation B,
    ((Equiv.Perm.sign ρ.1 : ℤ) : ℂ) *
      activeBlockTensor (matrixBlockMeasure P D n)
        (matrixBlockFactor P D S 0 (ρ.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B)))) B x

theorem SupportCompatible.active_tensor_eq_erased (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (z : ℂ)
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
    activeBlockTensor (matrixBlockMeasure P D n) (matrixBlockFactor P D S z σ) B x =
      activeBlockTensor (matrixBlockMeasure P D n)
        (matrixBlockFactor P D S 0 (hB.activePermutation.subtypeCongr
          (1 : Equiv.Perm (InactiveVertices B)))) B x := by
  rw [activeBlockTensor_parameter_independent P D S z 0]
  apply activeBlockTensor_eq_of_agree
  intro i hi
  rw [Equiv.Perm.subtypeCongr.left_apply _ _ hi]
  rfl

theorem SupportCompatible.signed_tensor_eq_product (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ)
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (∏ b, centeredBlockFactor (matrixBlockMeasure P D n) (matrixBlockFactor P D S z σ) B
        b (x b)) =
      (((Equiv.Perm.sign hB.activePermutation : ℤ) : ℂ) *
        activeBlockTensor (matrixBlockMeasure P D n)
          (matrixBlockFactor P D S 0 (hB.activePermutation.subtypeCongr
            (1 : Equiv.Perm (InactiveVertices B)))) B x) *
      (((Equiv.Perm.sign hB.complementPermutation : ℤ) : ℂ) *
        permutationMean P (fun i j : InactiveVertices B => S i j) z hB.complementPermutation) := by
  rw [centered_tensor_eq_active_mul_inactive,
    hB.inactiveBlockMean_eq_permutationMean P D S hS z,
    hB.active_tensor_eq_erased P D S z]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) =
      ((Equiv.Perm.sign hB.activePermutation : ℤ) : ℂ) *
        ((Equiv.Perm.sign hB.complementPermutation : ℤ) : ℂ) := by
    rw [hB.sign_decomposition]
    simp only [Units.val_mul, Int.cast_mul]
  rw [hsign]
  ring

/-- The unused transpositions collect to exactly the matching complement in
Proposition A.1. The remaining active polynomial is independent of `z`. -/
theorem matrixSupportComponent_eq_active_mul_matching (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ)
    (B : Finset (MatrixBlockIndex n))
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
    matrixSupportComponent P D S z B x = activeCyclePolynomial P D S B x *
      (matchingPolynomial S P.tau (supportVertices B)ᶜ).eval z := by
  classical
  let A (ρ : ActiveCyclePermutation B) : ℂ :=
    ((Equiv.Perm.sign ρ.1 : ℤ) : ℂ) *
      activeBlockTensor (matrixBlockMeasure P D n)
        (matrixBlockFactor P D S 0 (ρ.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B)))) B x
  let T (τ : {τ : Equiv.Perm (InactiveVertices B) // Function.Involutive τ}) : ℂ :=
    ((Equiv.Perm.sign τ.1 : ℤ) : ℂ) *
      permutationMean P (fun i j : InactiveVertices B => S i j) z τ.1
  calc
    _ = ∑ σ : {σ : Equiv.Perm (Fin n) // SupportCompatible σ B},
        ((Equiv.Perm.sign σ.1 : ℤ) : ℂ) *
          ∏ b, centeredBlockFactor (matrixBlockMeasure P D n)
            (matrixBlockFactor P D S z σ.1) B b (x b) := by
      rw [matrixSupportComponent_eq_compatible_sum P D S hS z B x]
      exact Finset.sum_subtype _ (by simp) _
    _ = ∑ σ : {σ : Equiv.Perm (Fin n) // SupportCompatible σ B},
        A ((compatiblePermutationEquiv B σ).1) * T ((compatiblePermutationEquiv B σ).2) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact σ.property.signed_tensor_eq_product P D S hS z x
    _ = ∑ p : ActiveCyclePermutation B ×
        {τ : Equiv.Perm (InactiveVertices B) // Function.Involutive τ}, A p.1 * T p.2 :=
      (compatiblePermutationEquiv B).sum_comp (fun p => A p.1 * T p.2)
    _ = (∑ ρ, A ρ) * ∑ τ, T τ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ = _ := by
      change activeCyclePolynomial P D S B x * (∑ τ, T τ) = _
      congr 1
      exact inactive_involution_sum_eq_matchingPolynomial P S z B

end EllipticLaw
