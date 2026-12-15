module

public import EllipticLaw.Appendix.FirstMomentExpansion
public import EllipticLaw.Appendix.OrthogonalDecomposition

/-!
# Appendix A.1: active-support decomposition of the actual determinant

Diagonal labels and unordered pairs are put in one dependent finite product.
The coordinate regrouping preserves the concrete matrix sampling law. This
allows the abstract orthogonal block expansion to be applied to the actual
determinant, with no model assumptions introduced as axioms.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

abbrev MatrixBlockIndex (n : ℕ) := Fin n ⊕ UpperEdge n

abbrev matrixBlockCoordinates (P : PairLaw) (D : DiagonalLaw) (n : ℕ) : MatrixBlockIndex n → Type
  | .inl _ => Coordinates D.dim
  | .inr _ => Coordinates P.dim

@[reducible] instance matrixBlockMeasurableSpace (P : PairLaw) (D : DiagonalLaw) (n : ℕ)
    (b : MatrixBlockIndex n) : MeasurableSpace (matrixBlockCoordinates P D n b) :=
  match b with
  | .inl _ => inferInstanceAs (MeasurableSpace (Coordinates D.dim))
  | .inr _ => inferInstanceAs (MeasurableSpace (Coordinates P.dim))

abbrev matrixBlockMeasure (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    (b : MatrixBlockIndex n) → Measure (matrixBlockCoordinates P D n b)
  | .inl _ => D.law
  | .inr _ => P.law

instance matrixBlockProbability (P : PairLaw) (D : DiagonalLaw) (n : ℕ)
    (b : MatrixBlockIndex n) : IsProbabilityMeasure (matrixBlockMeasure P D n b) := by
  cases b with
  | inl i => change IsProbabilityMeasure D.law; infer_instance
  | inr e => change IsProbabilityMeasure P.law; infer_instance

def matrixBlockSampleEquiv (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    ((b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) ≃ᵐ SampleSpace P D n :=
  MeasurableEquiv.sumPiEquivProdPi (matrixBlockCoordinates P D n)

theorem matrixBlockSampleEquiv_measurePreserving (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    MeasurePreserving (matrixBlockSampleEquiv P D n)
      (Measure.pi (matrixBlockMeasure P D n)) (sampleMeasure P D n) :=
  measurePreserving_sumPiEquivProdPi (matrixBlockMeasure P D n)

def matrixBlockFactor (P : PairLaw) (D : DiagonalLaw) {n : ℕ} (S : Profile (Fin n))
    (z : ℂ) (σ : Equiv.Perm (Fin n)) :
    (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b → ℂ
  | .inl i => diagonalFactor D (S i i) z (decide (σ i = i))
  | .inr e => pairFactor P (S e.1.1 e.1.2)
      (decide (σ e.1.2 = e.1.1)) (decide (σ e.1.1 = e.1.2))

theorem matrixBlockFactor_memLp (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) (σ : Equiv.Perm (Fin n)) (b : MatrixBlockIndex n) :
    MemLp (matrixBlockFactor P D S z σ b) 2 (matrixBlockMeasure P D n b) := by
  cases b with
  | inl i => exact diagonalFactor_memLp D (S i i) z _
  | inr e => exact pairFactor_memLp P (S e.1.1 e.1.2) _ _

theorem matrixBlockFactor_prod (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) (σ : Equiv.Perm (Fin n))
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
    (∏ b, matrixBlockFactor P D S z σ b (x b)) =
      permutationTensor P D S z σ (matrixBlockSampleEquiv P D n x) := by
  rw [Fintype.prod_sum_type]
  rfl

theorem determinant_eq_matrixBlock_sum (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ)
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
    characteristicDeterminant (reciprocalMatrix P D S (matrixBlockSampleEquiv P D n x)) z =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ b, matrixBlockFactor P D S z σ b (x b) := by
  rw [determinant_eq_tensor_sum P D S hsym]
  apply Finset.sum_congr rfl
  intro σ _
  rw [matrixBlockFactor_prod]

def matrixSupportComponent (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) (B : Finset (MatrixBlockIndex n))
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) : ℂ :=
  blockProjection (matrixBlockMeasure P D n)
    (fun σ : Equiv.Perm (Fin n) => ((Equiv.Perm.sign σ : ℤ) : ℂ))
    (matrixBlockFactor P D S z) B x

theorem matrixSupportComponent_gram_zero (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) (B C : Finset (MatrixBlockIndex n)) (hne : B ≠ C) :
    (∫ x, matrixSupportComponent P D S z B x * conj (matrixSupportComponent P D S z C x)
      ∂Measure.pi (matrixBlockMeasure P D n)) = 0 :=
  blockProjection_gram_zero (matrixBlockMeasure P D n) _ _ B C
    (matrixBlockFactor_memLp P D S z) hne

/-- Exact orthogonal support expansion of the actual determinant second moment.
To obtain (A.1), the components must next be identified with disjoint cycle
configurations and their matching-complement coefficients. -/
theorem secondMoment_eq_active_support_sum (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ) :
    secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z =
      ∑ B : Finset (MatrixBlockIndex n),
        ∫ x, ‖matrixSupportComponent P D S z B x‖ ^ 2
          ∂Measure.pi (matrixBlockMeasure P D n) := by
  unfold secondMoment
  rw [← (matrixBlockSampleEquiv_measurePreserving P D n).integral_comp']
  simp_rw [determinant_eq_matrixBlock_sum P D S hsym]
  exact tensor_sum_second_moment_by_active_blocks (matrixBlockMeasure P D n)
    (fun σ : Equiv.Perm (Fin n) => ((Equiv.Perm.sign σ : ℤ) : ℂ))
    (matrixBlockFactor P D S z) (matrixBlockFactor_memLp P D S z)

end EllipticLaw
