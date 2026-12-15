module

public import EllipticLaw.Appendix.MatrixSupportDecomposition

/-!
# Appendix A.1: which block supports can survive

An active diagonal must be a fixed point. An active pair must be used by at least
one direction. An inactive pair must be used in both directions or neither, since
a single selected direction has zero mean. These elementary zero-factor rules
are the first step in classifying the surviving supports as cycle configurations.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

theorem centered_diagonalFactor (D : DiagonalLaw) (s : ℝ) (z : ℂ) (active : Bool)
    (x : Coordinates D.dim) :
    diagonalFactor D s z active x - (∫ y, diagonalFactor D s z active y ∂D.law) =
      if active then -(Real.sqrt s : ℂ) * D.label x else 0 := by
  rw [diagonalFactor_integral]
  cases active <;> simp [diagonalFactor]

theorem centered_pairFactor (P : PairLaw) {s : ℝ} (hs : 0 ≤ s)
    (upper lower : Bool) (x : Coordinates P.dim) :
    pairFactor P s upper lower x - (∫ y, pairFactor P s upper lower y ∂P.law) =
      if upper then
        (if lower then (s : ℂ) * (P.U x * P.V x - P.tau)
          else -(Real.sqrt s : ℂ) * P.U x)
      else (if lower then -(Real.sqrt s : ℂ) * P.V x else 0) := by
  rw [pairFactor_integral P hs]
  cases upper <;> cases lower
  · simp [pairFactor]
  · simp [pairFactor]
  · simp [pairFactor]
  · rw [pairFactor_both P hs]
    simp only [ite_true]
    ring

variable {n : ℕ}

def SupportCompatible (σ : Equiv.Perm (Fin n)) (B : Finset (MatrixBlockIndex n)) : Prop :=
  (∀ i, Sum.inl i ∈ B → σ i = i) ∧
    ∀ e : UpperEdge n,
      (Sum.inr e ∈ B → σ e.1.2 = e.1.1 ∨ σ e.1.1 = e.1.2) ∧
      (Sum.inr e ∉ B → (σ e.1.2 = e.1.1 ↔ σ e.1.1 = e.1.2))

noncomputable instance SupportCompatible.decidable (σ : Equiv.Perm (Fin n))
    (B : Finset (MatrixBlockIndex n)) : Decidable (SupportCompatible σ B) :=
  Classical.propDecidable _

/-- An active but unselected diagonal contributes zero. -/
theorem active_diagonal_factor_zero (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (z : ℂ) (σ : Equiv.Perm (Fin n))
    (B : Finset (MatrixBlockIndex n)) (i : Fin n)
    (hi : Sum.inl i ∈ B) (hσ : σ i ≠ i) (x : Coordinates D.dim) :
    centeredBlockFactor (matrixBlockMeasure P D n) (matrixBlockFactor P D S z σ) B
      (Sum.inl i) x = 0 := by
  unfold centeredBlockFactor
  simp only [hi, ite_true]
  change diagonalFactor D (S i i) z (decide (σ i = i)) x -
    (∫ y, diagonalFactor D (S i i) z (decide (σ i = i)) y ∂D.law) = 0
  rw [centered_diagonalFactor]
  simp [hσ]

/-- An active pair unused by both directions contributes zero. -/
theorem active_pair_factor_zero (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) (σ : Equiv.Perm (Fin n))
    (B : Finset (MatrixBlockIndex n)) (e : UpperEdge n)
    (he : Sum.inr e ∈ B) (hu : σ e.1.2 ≠ e.1.1) (hl : σ e.1.1 ≠ e.1.2)
    (x : Coordinates P.dim) :
    centeredBlockFactor (matrixBlockMeasure P D n) (matrixBlockFactor P D S z σ) B
      (Sum.inr e) x = 0 := by
  unfold centeredBlockFactor
  simp only [he, ite_true]
  change pairFactor P (S e.1.1 e.1.2) (decide (σ e.1.2 = e.1.1))
      (decide (σ e.1.1 = e.1.2)) x -
    (∫ y, pairFactor P (S e.1.1 e.1.2) (decide (σ e.1.2 = e.1.1))
      (decide (σ e.1.1 = e.1.2)) y ∂P.law) = 0
  rw [centered_pairFactor P (hS _ _)]
  simp [hu, hl]

/-- An inactive pair selected in just one direction has zero mean. -/
theorem inactive_pair_factor_zero (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) (σ : Equiv.Perm (Fin n))
    (B : Finset (MatrixBlockIndex n)) (e : UpperEdge n)
    (he : Sum.inr e ∉ B) (hxor : ¬(σ e.1.2 = e.1.1 ↔ σ e.1.1 = e.1.2))
    (x : Coordinates P.dim) :
    centeredBlockFactor (matrixBlockMeasure P D n) (matrixBlockFactor P D S z σ) B
      (Sum.inr e) x = 0 := by
  unfold centeredBlockFactor
  simp only [he, ite_false]
  change (∫ y, pairFactor P (S e.1.1 e.1.2) (decide (σ e.1.2 = e.1.1))
    (decide (σ e.1.1 = e.1.2)) y ∂P.law) = 0
  rw [pairFactor_integral P (hS _ _)]
  by_cases hu : σ e.1.2 = e.1.1 <;> by_cases hl : σ e.1.1 = e.1.2 <;>
    simp_all

/-- An incompatible permutation contributes the zero tensor to a support component. -/
theorem support_tensor_zero_of_not_compatible (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) (σ : Equiv.Perm (Fin n))
    (B : Finset (MatrixBlockIndex n)) (hnot : ¬SupportCompatible σ B)
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
    (∏ b, centeredBlockFactor (matrixBlockMeasure P D n) (matrixBlockFactor P D S z σ) B
      b (x b)) = 0 := by
  classical
  by_cases hd : ∀ i, Sum.inl i ∈ B → σ i = i
  · have hp : ¬∀ e : UpperEdge n,
        (Sum.inr e ∈ B → σ e.1.2 = e.1.1 ∨ σ e.1.1 = e.1.2) ∧
        (Sum.inr e ∉ B → (σ e.1.2 = e.1.1 ↔ σ e.1.1 = e.1.2)) := by
      intro hp
      exact hnot ⟨hd, hp⟩
    obtain ⟨e, he⟩ := not_forall.mp hp
    apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr e))
    by_cases heb : Sum.inr e ∈ B
    · have hu : σ e.1.2 ≠ e.1.1 := by tauto
      have hl : σ e.1.1 ≠ e.1.2 := by tauto
      exact active_pair_factor_zero P D S hS z σ B e heb hu hl (x (Sum.inr e))
    · have hx : ¬(σ e.1.2 = e.1.1 ↔ σ e.1.1 = e.1.2) := by tauto
      exact inactive_pair_factor_zero P D S hS z σ B e heb hx (x (Sum.inr e))
  · obtain ⟨i, hi⟩ := not_forall.mp hd
    have hib : Sum.inl i ∈ B := by tauto
    have his : σ i ≠ i := by tauto
    apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i))
    exact active_diagonal_factor_zero P D S z σ B i hib his (x (Sum.inl i))

/-- Restricting a support component to the permutations satisfying the exact
zero-factor rules loses no terms. -/
theorem matrixSupportComponent_eq_compatible_sum (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ)
    (B : Finset (MatrixBlockIndex n))
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
    matrixSupportComponent P D S z B x =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => SupportCompatible σ B),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ b, centeredBlockFactor (matrixBlockMeasure P D n) (matrixBlockFactor P D S z σ) B
            b (x b) := by
  classical
  unfold matrixSupportComponent blockProjection
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro σ _ hnot
  have hn : ¬SupportCompatible σ B := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnot
  rw [support_tensor_zero_of_not_compatible P D S hS z σ B hn, mul_zero]

theorem matrixSupportComponent_zero_of_no_compatible (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ)
    (B : Finset (MatrixBlockIndex n)) (hB : ¬∃ σ : Equiv.Perm (Fin n), SupportCompatible σ B)
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
    matrixSupportComponent P D S z B x = 0 := by
  unfold matrixSupportComponent blockProjection
  apply Finset.sum_eq_zero
  intro σ _
  rw [support_tensor_zero_of_not_compatible P D S hS z σ B
    (fun h => hB ⟨σ, h⟩), mul_zero]

end EllipticLaw
