module

public import EllipticLaw.Section4.PartialPermutationBounds
public import EllipticLaw.Section4.FiniteMarkedEvents

/-! # Specified-row events for two independent weighted permutations -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def permutationPairLaw (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hZ : 0 < Matrix.permanent T) : FiniteLaw (Equiv.Perm ι × Equiv.Perm ι) :=
  (permutationGibbsLaw T hT hZ).prod (permutationGibbsLaw T hT hZ)

def pairSpecifiedRows (I J : Finset ι) (f g : ι → ι) : Finset (Equiv.Perm ι × Equiv.Perm ι) := by
  classical
  exact Finset.univ.filter (fun p => (∀ i ∈ I, p.1 i = f i) ∧ ∀ j ∈ J, p.2 j = g j)

theorem pair_specified_rows_probability (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hZ : 0 < Matrix.permanent T) (I J : Finset ι) (f g : ι → ι) :
    (permutationPairLaw T hT hZ).eventMass (pairSpecifiedRows I J f g) =
      (Matrix.permanent (forcedRows T I f) / Matrix.permanent T) *
      (Matrix.permanent (forcedRows T J g) / Matrix.permanent T) := by
  classical
  rw [← gibbs_specified_rows_probability T hT hZ I f,
    ← gibbs_specified_rows_probability T hT hZ J g]
  unfold FiniteLaw.eventMass pairSpecifiedRows
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [permutationPairLaw, FiniteLaw.prod_mass]
  split_ifs <;> simp_all

theorem pair_specified_rows_probability_bound (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hZ : 0 < Matrix.permanent T) (hrow : ∀ i, ∑ j, T i j ≤ 1)
    (I J : Finset ι) (f g : ι → ι) :
    (permutationPairLaw T hT hZ).eventMass (pairSpecifiedRows I J f g) ≤
      ((∏ i ∈ I, T i (f i)) * ∏ j ∈ J, T j (g j)) / Matrix.permanent T ^ 2 := by
  rw [pair_specified_rows_probability]
  have hI := div_le_div_of_nonneg_right (forcedRows_permanent_bound T hT hrow I f) hZ.le
  have hJ := div_le_div_of_nonneg_right (forcedRows_permanent_bound T hT hrow J g) hZ.le
  have hprod := mul_le_mul hI hJ
    (div_nonneg (permanent_nonneg _ (forcedRows_nonneg T hT J g)) hZ.le)
    (div_nonneg (Finset.prod_nonneg (fun i _ => hT i (f i))) hZ.le)
  convert hprod using 1 <;> ring

end EllipticLaw.Section4
