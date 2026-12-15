module

public import EllipticLaw.Appendix.PermutationFactors

/-!
# Appendix A.1: an exact second-moment formula for the concrete random matrix

This establishes a finite double-permutation expansion of the actual determinant
second moment for every dimension. Its entries are products of local pair and
diagonal Gram integrals. The remaining combinatorial step toward (A.1) is to
group these terms by their common unordered cycle support and to collect mean
transpositions into matching polynomials.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

variable {n : ℕ}

def diagonalGram (D : DiagonalLaw) (s : ℝ) (z : ℂ) (active active' : Bool) : ℂ :=
  ∫ x, diagonalFactor D s z active x * conj (diagonalFactor D s z active' x) ∂D.law

def pairGram (P : PairLaw) (s : ℝ) (upper lower upper' lower' : Bool) : ℂ :=
  ∫ x, pairFactor P s upper lower x * conj (pairFactor P s upper' lower' x) ∂P.law

def permutationGram (P : PairLaw) (D : DiagonalLaw) (S : Profile (Fin n)) (z : ℂ)
    (σ π : Equiv.Perm (Fin n)) : ℂ :=
  (∏ i, diagonalGram D (S i i) z (decide (σ i = i)) (decide (π i = i))) *
    ∏ e : UpperEdge n, pairGram P (S e.1.1 e.1.2)
      (decide (σ e.1.2 = e.1.1)) (decide (σ e.1.1 = e.1.2))
      (decide (π e.1.2 = e.1.1)) (decide (π e.1.1 = e.1.2))

theorem permutationTensor_gram_integrable (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (z : ℂ) (σ π : Equiv.Perm (Fin n)) :
    Integrable (fun ω => permutationTensor P D S z σ ω *
      conj (permutationTensor P D S z π ω)) (sampleMeasure P D n) := by
  unfold permutationTensor sampleMeasure
  apply tensor_product_gram_integrable
  · intro i
    exact diagonalFactor_gram_integrable D (S i i) z _ _
  · intro e
    exact pairFactor_gram_integrable P (S e.1.1 e.1.2) _ _ _ _

theorem permutationTensor_gram_integral (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (z : ℂ) (σ π : Equiv.Perm (Fin n)) :
    (∫ ω, permutationTensor P D S z σ ω *
      conj (permutationTensor P D S z π ω) ∂sampleMeasure P D n) =
      permutationGram P D S z σ π := by
  unfold permutationTensor sampleMeasure permutationGram diagonalGram pairGram
  exact tensor_product_gram_integral _ _ _ _ _ _

/-- The moment `M_N(z)` is an ordinary finite integral under the mixed-moment
assumption of Theorem 1.2. Marginal fourth moments are not needed. -/
theorem determinant_square_integrable (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ) :
    Integrable (fun ω => ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖ ^ 2)
      (sampleMeasure P D n) := by
  apply (finite_sum_norm_sq_integrable (sampleMeasure P D n)
    (fun σ : Equiv.Perm (Fin n) => ((Equiv.Perm.sign σ : ℤ) : ℂ))
    (fun σ => permutationTensor P D S z σ)
    (fun σ π => permutationTensor_gram_integrable P D S z σ π)).congr
  filter_upwards [] with ω
  rw [determinant_eq_tensor_sum P D S hsym]

/-- A concrete, exact finite formula connecting the probability model to
permutation weights. The regrouping that yields the shorter cycle formula
in Proposition A.1 remains a separate combinatorial theorem. -/
theorem secondMoment_eq_double_permutation (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ) :
    (secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ π : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * conj ((Equiv.Perm.sign π : ℤ) : ℂ)) *
          permutationGram P D S z σ π := by
  unfold secondMoment
  simp_rw [determinant_eq_tensor_sum P D S hsym]
  rw [finite_sum_second_moment _ _ _
    (fun σ π => permutationTensor_gram_integrable P D S z σ π)]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro π _
  rw [permutationTensor_gram_integral]

end EllipticLaw
