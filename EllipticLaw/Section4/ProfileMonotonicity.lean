module

public import EllipticLaw.Section4.DiagonalVariance
public import EllipticLaw.Section4.BalancedEdgeFunctional

/-! # Entrywise profile reductions preserve the logarithmic hypotheses -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem averageLogRows_mono (T S : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hTS : ∀ i j, T i j ≤ S i j) (r : ℝ) : averageLogRows T r ≤ averageLogRows S r := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (Fintype.card ι))
  apply Finset.sum_le_sum
  intro i _
  have hrow := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hTS i j)
  have hdiv := div_le_div_of_nonneg_right hrow (sq_nonneg r)
  apply Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (rowVarianceSum_nonneg T hT i) (sq_nonneg r)))
  change (∑ j, T i j) / r ^ 2 ≤ (∑ j, S i j) / r ^ 2 at hdiv
  change 1 + (∑ j, T i j) / r ^ 2 ≤ 1 + (∑ j, S i j) / r ^ 2
  linarith

theorem vanishingMaxEntry_mono (T S : GeneralProfileSequence) (hS : VanishingMaxEntry S)
    (hTS : ∀ n i j, T.S n i j ≤ S.S n i j) : VanishingMaxEntry T := by
  obtain ⟨ε, he, hlim⟩ := hS
  exact ⟨ε, fun n i j => (hTS n i j).trans (he n i j), hlim⟩

theorem boundedLogRowAverage_mono (T S : GeneralProfileSequence) (hS : HasBoundedLogRowAverage S)
    (hTS : ∀ n i j, T.S n i j ≤ S.S n i j) : HasBoundedLogRowAverage T := by
  obtain ⟨B, hB⟩ := hS
  refine ⟨B, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (averageLogRows_mono (T.S n) (S.S n) (T.nonneg n) (hTS n) 1).trans
    (hB (Set.mem_range_self n))

def GeneralProfileSequence.eraseDiagonal (S : GeneralProfileSequence) : GeneralProfileSequence where
  S := fun n => removeDiagonal (S.S n)
  nonneg := fun n => removeDiagonal_nonneg (S.S n) (S.nonneg n)

theorem erasedDiagonal_vanishing (S : GeneralProfileSequence) (hS : VanishingMaxEntry S) :
    VanishingMaxEntry S.eraseDiagonal :=
  vanishingMaxEntry_mono _ S hS (fun n => removeDiagonal_le (S.S n) (S.nonneg n))

theorem erasedDiagonal_boundedLogRows (S : GeneralProfileSequence) (hS : HasBoundedLogRowAverage S) :
    HasBoundedLogRowAverage S.eraseDiagonal :=
  boundedLogRowAverage_mono _ S hS (fun n => removeDiagonal_le (S.S n) (S.nonneg n))

theorem AdmissibleEdgeProfile.mono {T S x : Profile ι} (hx : AdmissibleEdgeProfile T x)
    (hT : ∀ i j, 0 ≤ T i j) (hTS : ∀ i j, T i j ≤ S i j) : AdmissibleEdgeProfile S x where
  nonneg := hx.nonneg
  balanced := hx.balanced
  row_le_one := hx.row_le_one
  supported := fun i j hij => hx.supported i j (le_antisymm (by simpa only [hij] using hTS i j) (hT i j))

theorem edgeVariationalFunctional_mono_profile {T S x : Profile ι}
    (hx : AdmissibleEdgeProfile T x) (hT : ∀ i j, 0 ≤ T i j)
    (hTS : ∀ i j, T i j ≤ S i j) (q : ι → ℝ) :
    edgeVariationalFunctional T q x ≤ edgeVariationalFunctional S q x := by
  have hh : (∑ i, ∑ j, x i j * Real.log (T i j)) ≤ ∑ i, ∑ j, x i j * Real.log (S i j) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hz : x i j = 0
    · simp only [hz, zero_mul, le_refl]
    · have ht : 0 < T i j := lt_of_le_of_ne (hT i j) (Ne.symm (fun ht => hz (hx.supported i j ht)))
      exact mul_le_mul_of_nonneg_left (Real.log_le_log ht (hTS i j)) (hx.nonneg i j)
  unfold edgeVariationalFunctional
  linarith

end EllipticLaw.Section4
