module

public import EllipticLaw.Appendix.DiagonalRepair

/-! # Appendix A.2: diagonal mass of the supported trial matrix -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false

theorem trialOffDiagonal_row_le_on_good {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j)
    (good : Finset ι) {c : ℝ} (hc : 0 < c)
    (hrow : ∀ i ∈ good, ∑ j, S i j ≤ c) (i : ι) :
    ∑ j, trialOffDiagonal S good c i j ≤ 1 := by
  classical
  by_cases hi : i ∈ good
  · calc
      _ ≤ ∑ j, S i j / c := by
        apply Finset.sum_le_sum
        intro j _
        unfold trialOffDiagonal
        split_ifs
        · rfl
        · exact div_nonneg (hS i j) hc.le
      _ = (∑ j, S i j) / c := (Finset.sum_div _ _ _).symm
      _ ≤ 1 := (div_le_one hc).mpr (hrow i hi)
  · simp [trialOffDiagonal, hi]

theorem trialOffDiagonal_total (S : Profile ι) (good : Finset ι) (c : ℝ) :
    (∑ i, ∑ j, trialOffDiagonal S good c i j) =
      (∑ i ∈ good, ∑ j ∈ good.erase i, S i j) / c := by
  classical
  have he (i j : ι) : trialOffDiagonal S good c i j =
      if i ∈ good then (if j ∈ good.erase i then S i j / c else 0) else 0 := by
    by_cases hi : i ∈ good <;> by_cases hj : j ∈ good <;> by_cases hij : i = j <;>
      simp [trialOffDiagonal, hi, hj, hij, ne_comm]
  simp_rw [he]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_mem]
  simp_rw [← Finset.sum_div]

theorem retained_row_identity (S : Profile ι) (good : Finset ι) (i : ι) (hi : i ∈ good) :
    (∑ j ∈ good.erase i, S i j) = (∑ j, S i j) - S i i - ∑ j ∈ goodᶜ, S i j := by
  have h₁ := Finset.sum_add_sum_compl good (fun j => S i j)
  have h₂ := Finset.sum_erase_add good (fun j => S i j) hi
  linarith

theorem good_to_bad_mass_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hcol : ∀ j, ∑ i, S i j ≤ 1) (good : Finset ι) :
    (∑ i ∈ good, ∑ j ∈ goodᶜ, S i j) ≤ (goodᶜ.card : ℝ) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _j ∈ goodᶜ, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact (Finset.sum_le_univ_sum_of_nonneg (fun i => hS i j)).trans (hcol j)
    _ = _ := by simp

theorem retained_total_lower (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hcol : ∀ j, ∑ i, S i j ≤ 1) (good : Finset ι) (t δ ε : ℝ)
    (hrow : ∀ i ∈ good, t - δ ≤ ∑ j, S i j) (hdiag : ∀ i, S i i ≤ ε) :
    (good.card : ℝ) * (t - δ - ε) - goodᶜ.card ≤
      ∑ i ∈ good, ∑ j ∈ good.erase i, S i j := by
  have hr : (good.card : ℝ) * (t - δ - ε) -
      (∑ i ∈ good, ∑ j ∈ goodᶜ, S i j) ≤ ∑ i ∈ good, ∑ j ∈ good.erase i, S i j := by
    calc
      _ = ∑ i ∈ good, (t - δ - ε - ∑ j ∈ goodᶜ, S i j) := by
        rw [Finset.sum_sub_distrib]
        simp
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [retained_row_identity S good i hi]
        linarith [hrow i hi, hdiag i]
  linarith [good_to_bad_mass_le S hS hcol good]

theorem trial_diagonal_mass_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hcol : ∀ j, ∑ i, S i j ≤ 1) (good : Finset ι) (t δ ε c : ℝ)
    (hc : 0 < c) (hslack : 0 ≤ c - t + δ + ε)
    (hrow : ∀ i ∈ good, t - δ ≤ ∑ j, S i j) (hdiag : ∀ i, S i i ≤ ε) :
    Matrix.trace (diagonalCompletion (trialOffDiagonal S good c)) ≤
      (goodᶜ.card : ℝ) +
        ((Fintype.card ι : ℝ) * (c - t + δ + ε) + goodᶜ.card) / c := by
  rw [diagonalCompletion_trace (fun i => trialOffDiagonal_diag S good c i), trialOffDiagonal_total]
  apply (mul_le_mul_iff_of_pos_right hc).mp
  rw [sub_mul, add_mul, div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hc.ne']
  have hr := retained_total_lower S hS hcol good t δ ε hrow hdiag
  have hcard : (good.card : ℝ) + (goodᶜ.card : ℝ) = Fintype.card ι := by
    exact_mod_cast Finset.card_add_card_compl good
  have hm := mul_nonneg hslack (Nat.cast_nonneg (goodᶜ.card) : (0 : ℝ) ≤ goodᶜ.card)
  rw [← hcard]
  nlinarith

theorem trial_matrix_stochastic (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (good : Finset ι) {c : ℝ} (hc : 0 < c)
    (hrow : ∀ i ∈ good, ∑ j, S i j ≤ c) :
    SymmetricStochastic (diagonalCompletion (trialOffDiagonal S good c)) :=
  diagonalCompletion_stochastic (trialOffDiagonal_nonneg hS good hc)
    (trialOffDiagonal_symmetric hsym good c)
    (trialOffDiagonal_row_le_on_good hS good hc hrow)

end EllipticLaw
