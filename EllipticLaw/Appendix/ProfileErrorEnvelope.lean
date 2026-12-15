module

public import EllipticLaw.Appendix.ProfileBounds

/-! # Mean-error propagation through substochastic profiles

Positive profile iteration propagates a row-error vector without increasing its
sum when column sums are at most one. Partial sums provide an envelope stable
under one additional weighted step. No limiting conclusion is assumed.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

def profileErrorIterate (S : Profile ι) (d : ι → ℝ) : ℕ → ι → ℝ
  | 0, i => d i
  | n + 1, i => ∑ j, S i j * profileErrorIterate S d n j

def profileErrorEnvelope (S : Profile ι) (d : ι → ℝ) (n : ℕ) (i : ι) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), profileErrorIterate S d k i

theorem profileErrorIterate_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (n : ℕ) (i : ι) : 0 ≤ profileErrorIterate S d n i := by
  induction n generalizing i with
  | zero => exact hd i
  | succ n ih =>
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hS i j) (ih j))

theorem profileErrorEnvelope_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (n : ℕ) (i : ι) : 0 ≤ profileErrorEnvelope S d n i :=
  Finset.sum_nonneg (fun k _ => profileErrorIterate_nonneg S hS d hd k i)

theorem profileErrorEnvelope_mono (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) {m n : ℕ} (hmn : m ≤ n) (i : ι) :
    profileErrorEnvelope S d m i ≤ profileErrorEnvelope S d n i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
  intro k hk hnot
  exact profileErrorIterate_nonneg S hS d hd k i

theorem rowError_le_profileErrorEnvelope (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (n : ℕ) (i : ι) : d i ≤ profileErrorEnvelope S d n i := by
  have hh := profileErrorEnvelope_mono S hS d hd (m := 0) (Nat.zero_le n) i
  simpa only [profileErrorEnvelope, Nat.zero_add, Finset.sum_range_one, profileErrorIterate] using! hh

theorem profileErrorEnvelope_weighted_step (S : Profile ι) (_hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (n : ℕ) (i : ι) :
    (∑ j, S i j * profileErrorEnvelope S d n j) ≤ profileErrorEnvelope S d (n + 1) i := by
  have he : (∑ j, S i j * profileErrorEnvelope S d n j) =
      ∑ k ∈ Finset.range (n + 1), profileErrorIterate S d (k + 1) i := by
    simp only [profileErrorEnvelope, Finset.mul_sum, profileErrorIterate]
    exact Finset.sum_comm
  rw [he]
  conv_rhs => rw [profileErrorEnvelope, Finset.sum_range_succ']
  exact le_add_of_nonneg_right (hd i)

theorem profileErrorEnvelope_weighted_subsum (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (n : ℕ) (i : ι) (J : Finset ι) :
    (∑ j ∈ J, S i j * profileErrorEnvelope S d n j) ≤ profileErrorEnvelope S d (n + 1) i := by
  classical
  apply le_trans ?_ (profileErrorEnvelope_weighted_step S hS d hd n i)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
  intro j hj hnot
  exact mul_nonneg (hS i j) (profileErrorEnvelope_nonneg S hS d hd n j)

theorem profileErrorIterate_sum_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hcol : ∀ j, ∑ i, S i j ≤ 1) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (n : ℕ) :
    (∑ i, profileErrorIterate S d n i) ≤ ∑ i, d i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    apply le_trans ?_ ih
    calc
      _ = ∑ j, (∑ i, S i j) * profileErrorIterate S d n j := by
        simp only [profileErrorIterate, Finset.sum_mul]
        exact Finset.sum_comm
      _ ≤ ∑ j, profileErrorIterate S d n j := by
        apply Finset.sum_le_sum
        intro j hj
        have hh := mul_le_mul_of_nonneg_right (hcol j) (profileErrorIterate_nonneg S hS d hd n j)
        simpa only [one_mul] using! hh

theorem profileErrorEnvelope_sum_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hcol : ∀ j, ∑ i, S i j ≤ 1) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (n : ℕ) :
    (∑ i, profileErrorEnvelope S d n i) ≤ (n + 1 : ℝ) * ∑ i, d i := by
  calc
    _ = ∑ k ∈ Finset.range (n + 1), ∑ i, profileErrorIterate S d k i := by
      unfold profileErrorEnvelope
      exact Finset.sum_comm
    _ ≤ ∑ _k ∈ Finset.range (n + 1), ∑ i, d i :=
      Finset.sum_le_sum (fun k hk => profileErrorIterate_sum_le S hS hcol d hd k)
    _ = _ := by simp

theorem profile_column_sum_le_of_symmetric (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (hrow : ∀ i, ∑ j, S i j ≤ 1) (j : ι) : ∑ i, S i j ≤ 1 := by
  simpa only [hsym] using! hrow j

end EllipticLaw
