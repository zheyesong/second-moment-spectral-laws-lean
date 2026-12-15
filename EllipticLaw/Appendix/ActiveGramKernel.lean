module

public import EllipticLaw.Appendix.LocalCycleGram
public import EllipticLaw.Appendix.ActiveMeanFactors
public import EllipticLaw.Appendix.SupportRigidity

/-!
# Appendix A.1: the active Gram kernel depends only on `gamma` and `kappa`

Support rigidity rules out a transposition on one side paired with a single
orientation on the other. Thus every surviving local Gram factor is one of
the five explicit second-moment formulas.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

variable {n : ℕ}

def supportPairKernel (P : PairLaw) (S : Profile (Fin n))
    (σ π : Equiv.Perm (Fin n)) (e : UpperEdge n) : ℂ :=
  if σ e.1.2 = e.1.1 ∧ σ e.1.1 = e.1.2 then
    ((S e.1.1 e.1.2 ^ 2 * P.gamma : ℝ) : ℂ)
  else if σ e.1.2 = e.1.1 then
    if π e.1.2 = e.1.1 then (S e.1.1 e.1.2 : ℂ) else (S e.1.1 e.1.2 : ℂ) * P.kappa
  else if π e.1.2 = e.1.1 then (S e.1.1 e.1.2 : ℂ) * conj P.kappa
    else (S e.1.1 e.1.2 : ℂ)

theorem SupportCompatible.centeredPairGram_eq_kernel (P : PairLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (e : UpperEdge n) (he : Sum.inr e ∈ B) :
    centeredPairGram P (S e.1.1 e.1.2) (decide (σ e.1.2 = e.1.1))
      (decide (σ e.1.1 = e.1.2)) (decide (π e.1.2 = e.1.1))
      (decide (π e.1.1 = e.1.2)) = supportPairKernel P S σ π e := by
  have hs := (hσ.2 e).1 he
  have hp := (hπ.2 e).1 he
  have ht := hσ.active_transposition_iff hπ e he
  by_cases hu : σ e.1.2 = e.1.1 <;> by_cases hl : σ e.1.1 = e.1.2 <;>
    by_cases hv : π e.1.2 = e.1.1 <;> by_cases hk : π e.1.1 = e.1.2 <;>
    simp_all [supportPairKernel, centeredPairGram_transposition P (hS _ _),
      centeredPairGram_upper_upper P (hS _ _), centeredPairGram_lower_lower P (hS _ _),
      centeredPairGram_upper_lower P (hS _ _), centeredPairGram_lower_upper P (hS _ _)]

def activeLocalGram (P : PairLaw) (D : DiagonalLaw) (S : Profile (Fin n))
    (B : Finset (MatrixBlockIndex n)) (σ π : Equiv.Perm (Fin n)) (b : MatrixBlockIndex n) : ℂ :=
  ∫ x, activeOnlyBlockFactor (matrixBlockMeasure P D n) (matrixBlockFactor P D S 0 σ) B b x *
    conj (activeOnlyBlockFactor (matrixBlockMeasure P D n)
      (matrixBlockFactor P D S 0 π) B b x) ∂matrixBlockMeasure P D n b

theorem SupportCompatible.activeLocalGram_diagonal (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B) (i : Fin n) :
    activeLocalGram P D S B σ π (Sum.inl i) = if Sum.inl i ∈ B then (S i i : ℂ) else 1 := by
  unfold activeLocalGram activeOnlyBlockFactor
  by_cases hi : Sum.inl i ∈ B
  · simp only [hi, ite_true]
    change (∫ x, (diagonalFactor D (S i i) 0 (decide (σ i = i)) x -
        ∫ y, diagonalFactor D (S i i) 0 (decide (σ i = i)) y ∂D.law) *
      conj (diagonalFactor D (S i i) 0 (decide (π i = i)) x -
        ∫ y, diagonalFactor D (S i i) 0 (decide (π i = i)) y ∂D.law) ∂D.law) = _
    simp only [hσ.1 i hi, hπ.1 i hi, decide_true]
    exact D.centered_diagonal_gram (hS i i) 0
  · simp [hi]

theorem SupportCompatible.activeLocalGram_pair (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B) (e : UpperEdge n) :
    activeLocalGram P D S B σ π (Sum.inr e) =
      if Sum.inr e ∈ B then supportPairKernel P S σ π e else 1 := by
  unfold activeLocalGram activeOnlyBlockFactor
  by_cases he : Sum.inr e ∈ B
  · simp only [he, ite_true]
    exact hσ.centeredPairGram_eq_kernel P S hS hπ e he
  · simp [he]

def activeGramKernel (P : PairLaw) (S : Profile (Fin n))
    (B : Finset (MatrixBlockIndex n)) (σ π : Equiv.Perm (Fin n)) : ℂ :=
  (∏ i : Fin n, if Sum.inl i ∈ B then (S i i : ℂ) else 1) *
    ∏ e : UpperEdge n, if Sum.inr e ∈ B then supportPairKernel P S σ π e else 1

theorem SupportCompatible.active_tensor_gram_eq_kernel (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B) :
    (∫ x, activeBlockTensor (matrixBlockMeasure P D n) (matrixBlockFactor P D S 0 σ) B x *
      conj (activeBlockTensor (matrixBlockMeasure P D n) (matrixBlockFactor P D S 0 π) B x)
      ∂Measure.pi (matrixBlockMeasure P D n)) = activeGramKernel P S B σ π := by
  simp_rw [activeBlockTensor_eq_product]
  rw [tensor_gram_integral (matrixBlockMeasure P D n), Fintype.prod_sum_type]
  change (∏ i : Fin n, activeLocalGram P D S B σ π (Sum.inl i)) *
    (∏ e : UpperEdge n, activeLocalGram P D S B σ π (Sum.inr e)) = _
  simp_rw [hσ.activeLocalGram_diagonal P D S hS hπ, hσ.activeLocalGram_pair P D S hS hπ]
  rfl

end EllipticLaw
