module

public import EllipticLaw.Section4.GibbsRevealRowEntropy

/-! # Uniform row-entropy control for activities bounded below, as in (4.31) -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem activityMatrix_row_sum (S : Profile ι) (q : ι → ℝ) (i : ι) :
    rowVarianceSum (activityMatrix S q) i = rowVarianceSum S i + q i := by
  simp [rowVarianceSum, activityMatrix, Finset.sum_add_distrib, Matrix.diagonal_apply]

theorem activityMatrix_row_pos (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (i : ι) :
    0 < rowVarianceSum (activityMatrix S q) i := by
  rw [activityMatrix_row_sum]
  exact add_pos_of_nonneg_of_pos (rowVarianceSum_nonneg S hS i) (hq i)

theorem log_activity_row_permanent_gap_upper (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hqq : ∀ i, q₀ ≤ q i) :
    (∑ i, Real.log (rowVarianceSum (activityMatrix S q) i)) -
      Real.log (Matrix.permanent (activityMatrix S q)) ≤
        ∑ i, Real.log (1 + rowVarianceSum S i / q₀) := by
  have hp := Real.log_le_log (Finset.prod_pos (fun i _ => hq i))
    (activity_permanent_ge_product S q hS (fun i => (hq i).le))
  rw [Real.log_prod (fun i _ => (hq i).ne')] at hp
  have ht (i : ι) : Real.log (rowVarianceSum (activityMatrix S q) i) - Real.log (q i) ≤
      Real.log (1 + rowVarianceSum S i / q₀) := by
    have hd := rowVarianceSum_nonneg S hS i
    rw [← Real.log_div (activityMatrix_row_pos S q hS hq i).ne' (hq i).ne', activityMatrix_row_sum]
    have he : (rowVarianceSum S i + q i) / q i = 1 + rowVarianceSum S i / q i := by
      field_simp [(hq i).ne']
      <;> ring
    rw [he]
    apply Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hd (hq i).le))
    have hh := div_le_div_of_nonneg_left hd hq₀ (hqq i)
    linarith
  calc
    _ ≤ (∑ i, Real.log (rowVarianceSum (activityMatrix S q) i)) - ∑ i, Real.log (q i) := by linarith
    _ = ∑ i, (Real.log (rowVarianceSum (activityMatrix S q) i) - Real.log (q i)) := by
      rw [Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => ht i)

def activityGibbsLaw (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    FiniteLaw (Equiv.Perm ι) :=
  permutationGibbsLaw (activityMatrix S q) (activityMatrix_nonneg S q hS (fun i => (hq i).le))
    (activity_permanent_pos S q hS hq)

def activityRowRelativeEntropySum (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (P : FiniteLaw (Equiv.Perm ι)) : ℝ :=
  rowRelativeEntropySum (activityMatrix S q) (activityMatrix_nonneg S q hS (fun i => (hq i).le))
    (activityMatrix_row_pos S q hS hq) P

theorem activity_gibbs_reveal_row_entropy_bound [Nonempty ι] (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hqq : ∀ i, q₀ ≤ q i) (bits : ι → Equiv.Perm ι → Bool) (m : ℕ) (hm : 0 < m) :
    randomRevealAverage (activityGibbsLaw S q hS hq) bits m hm
      (fun Q => activityRowRelativeEntropySum S q hS hq Q) ≤
        (∑ i, Real.log (1 + rowVarianceSum S i / q₀)) + m * Real.log 2 := by
  have hh := gibbs_reveal_rowRelativeEntropy_upper (activityMatrix S q)
    (activityMatrix_nonneg S q hS (fun i => (hq i).le)) (activityMatrix_row_pos S q hS hq)
    (activity_permanent_pos S q hS hq) bits m hm
  have hg := log_activity_row_permanent_gap_upper S q hS hq hq₀ hqq
  exact hh.trans (by linarith)

end EllipticLaw.Section4
