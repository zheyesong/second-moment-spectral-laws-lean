module

public import EllipticLaw.Section4.PermanentBounds

/-! # The normalized reference second moments in Proposition 4.3 -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def referenceSecondProfile (S : Profile ι) (q : ι → ℝ) (M : ℝ) : Profile ι :=
  fun i j => (S i j + if i = j then q i else 0) / (M + q i)

theorem referenceSecondProfile_nonneg (S : Profile ι) (q : ι → ℝ) {M : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (hM : 0 < M) :
    ∀ i j, 0 ≤ referenceSecondProfile S q M i j := by
  intro i j
  apply div_nonneg
  · split_ifs <;> first | exact add_nonneg (hS i j) (hq i) | simpa using hS i j
  · linarith [hq i]

theorem referenceSecondProfile_split (S : Profile ι) (q : ι → ℝ) (M : ℝ) (i j : ι) :
    referenceSecondProfile S q M i j = S i j / (M + q i) +
      if i = j then q i / (M + q i) else 0 := by
  unfold referenceSecondProfile
  split_ifs <;> simp only [add_div, zero_div]

theorem referenceSecondProfile_row_sum (S : Profile ι) (q : ι → ℝ) {M : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hM : 0 < M) (hrow : ∀ i, ∑ j, S i j ≤ M) (i : ι) :
    (∑ j, referenceSecondProfile S q M i j) ≤ 1 := by
  simp only [referenceSecondProfile, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply (div_le_one (by linarith [hq i] : 0 < M + q i)).mpr
  linarith [hrow i]

theorem referenceSecondProfile_column_sum (S : Profile ι) (q : ι → ℝ) {M : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (hM : 0 < M)
    (hcol : ∀ j, ∑ i, S i j ≤ M) (j : ι) :
    (∑ i, referenceSecondProfile S q M i j) ≤ 2 := by
  simp_rw [referenceSecondProfile_split]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hv : (∑ i, S i j / (M + q i)) ≤ 1 := by
    calc
      _ ≤ ∑ i, S i j / M := Finset.sum_le_sum (fun i _ =>
        div_le_div_of_nonneg_left (hS i j) hM (le_add_of_nonneg_right (hq i)))
      _ = (∑ i, S i j) / M := (Finset.sum_div _ _ _).symm
      _ ≤ 1 := (div_le_one hM).mpr (hcol j)
  have hqj : q j / (M + q j) ≤ 1 := (div_le_one (by linarith [hq j])).mpr (by linarith)
  linarith

theorem referenceSecondProfile_off_diagonal (S : Profile ι) (q : ι → ℝ) {M ε : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (hM : 0 < M)
    (hentry : ∀ i j, S i j ≤ M * ε) :
    ∀ i j, i ≠ j → referenceSecondProfile S q M i j ≤ ε := by
  intro i j hij
  rw [referenceSecondProfile, if_neg hij, add_zero]
  exact (div_le_div_of_nonneg_left (hS i j) hM (le_add_of_nonneg_right (hq i))).trans
    ((div_le_iff₀ hM).mpr (by simpa only [mul_comm] using hentry i j))

theorem referenceSecondProfile_permanent_lower (S : Profile ι) (q : ι → ℝ) {M : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (hM : 0 < M) :
    (∏ i, q i / (M + q i)) ≤ Matrix.permanent (referenceSecondProfile S q M) := by
  rw [← Matrix.permanent_diagonal]
  apply permanent_mono _ _
  · intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact div_nonneg (hq i) (by linarith [hq i])
    · simp only [Matrix.diagonal_apply_ne _ hij, le_refl]
  · intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, referenceSecondProfile, ite_true]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (hS i i)) (by linarith [hq i])
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact referenceSecondProfile_nonneg S q hS hq hM i j

theorem referenceSecondProfile_permanent_pos (S : Profile ι) (q : ι → ℝ) {M : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hM : 0 < M) :
    0 < Matrix.permanent (referenceSecondProfile S q M) :=
  (Finset.prod_pos (fun i _ => div_pos (hq i) (by linarith [hq i]))).trans_le
    (referenceSecondProfile_permanent_lower S q hS (fun i => (hq i).le) hM)

theorem referenceSecondProfile_log_permanent_lower (S : Profile ι) (q : ι → ℝ) {M : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hM : 0 < M) :
    -Real.log (Matrix.permanent (referenceSecondProfile S q M)) ≤ ∑ i, Real.log (1 + M / q i) := by
  have hp (i : ι) : 0 < q i / (M + q i) := div_pos (hq i) (by linarith [hq i])
  have hh := Real.log_le_log (Finset.prod_pos (fun i _ => hp i))
    (referenceSecondProfile_permanent_lower S q hS (fun i => (hq i).le) hM)
  rw [Real.log_prod (fun i _ => (hp i).ne')] at hh
  have he (i : ι) : Real.log (q i / (M + q i)) = -Real.log (1 + M / q i) := by
    have hi : 1 + M / q i = (M + q i) / q i := by field_simp [(hq i).ne']; ring
    rw [hi, Real.log_div (by linarith [hq i] : M + q i ≠ 0) (hq i).ne',
      Real.log_div (hq i).ne' (by linarith [hq i] : M + q i ≠ 0)]
    ring
  simp_rw [he] at hh
  rw [Finset.sum_neg_distrib] at hh
  linarith

end EllipticLaw.Section4
