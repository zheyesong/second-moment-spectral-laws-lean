module

public import EllipticLaw.Section4.NormalizedRelativeEntropy
public import EllipticLaw.Section4.FiniteVectorEntropy
public import EllipticLaw.Section4.GibbsEnergy
public import EllipticLaw.Section4.RowColumnNormalization

/-! # Row reference laws and relative entropy of permutation marginals -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowProbabilityLaw (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, 0 < rowVarianceSum A i) (i : ι) : FiniteLaw ι :=
  normalizedWeightLaw (fun j => A i j) (hA i) (hrow i)

theorem rowProbabilityLaw_mass (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, 0 < rowVarianceSum A i) (i j : ι) :
    (rowProbabilityLaw A hA hrow i).mass j = A i j / rowVarianceSum A i := rfl

def permutationRowLaw (P : FiniteLaw (Equiv.Perm ι)) (i : ι) : FiniteLaw ι :=
  P.map (fun σ => σ i)

theorem permutationRowLaw_mass (P : FiniteLaw (Equiv.Perm ι)) (i j : ι) :
    (permutationRowLaw P i).mass j = edgeMarginal P i j := rfl

theorem permutation_entropy_le_sum_row_entropy (P : FiniteLaw (Equiv.Perm ι)) :
    P.entropy ≤ ∑ i, (permutationRowLaw P i).entropy := by
  have he := P.entropy_map_of_injective (fun σ : Equiv.Perm ι => fun i => σ i)
    (fun _ _ h => Equiv.ext (congrFun h))
  have hh := P.entropy_vector_le (fun σ : Equiv.Perm ι => fun i => σ i)
  rw [he] at hh
  exact hh

theorem permutation_row_relativeEntropy_identity (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, 0 < rowVarianceSum A i) (P : FiniteLaw (Equiv.Perm ι)) (i : ι)
    (hsupport : ∀ j, A i j = 0 → edgeMarginal P i j = 0) :
    (permutationRowLaw P i).relativeEntropy (rowProbabilityLaw A hA hrow i) =
      Real.log (rowVarianceSum A i) - (∑ j, edgeMarginal P i j * Real.log (A i j)) -
        (permutationRowLaw P i).entropy := by
  have hh := (permutationRowLaw P i).relativeEntropy_normalizedWeightLaw
    (fun j => A i j) (hA i) (hrow i) hsupport
  simpa only [rowProbabilityLaw, weightTotal, rowVarianceSum, permutationRowLaw_mass] using hh

def rowRelativeEntropySum (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, 0 < rowVarianceSum A i) (P : FiniteLaw (Equiv.Perm ι)) : ℝ :=
  ∑ i, (permutationRowLaw P i).relativeEntropy (rowProbabilityLaw A hA hrow i)

theorem rowRelativeEntropySum_upper (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, 0 < rowVarianceSum A i) (P : FiniteLaw (Equiv.Perm ι))
    (hsupport : ∀ i j, A i j = 0 → edgeMarginal P i j = 0) :
    rowRelativeEntropySum A hA hrow P ≤ (∑ i, Real.log (rowVarianceSum A i)) -
      (∑ i, ∑ j, edgeMarginal P i j * Real.log (A i j)) - P.entropy := by
  have hh := permutation_entropy_le_sum_row_entropy P
  unfold rowRelativeEntropySum
  simp_rw [permutation_row_relativeEntropy_identity A hA hrow P _ (hsupport _)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith

end EllipticLaw.Section4
