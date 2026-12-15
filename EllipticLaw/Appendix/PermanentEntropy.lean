module

public import EllipticLaw.Appendix.TrialMatrixSupport

/-!
# Appendix A.2: entropy cost of the supported trial matrix

This evaluates the lower bound functional appearing in Gurvits's supported
permanent inequality. The permanent inequality itself is not assumed or
asserted in this file.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

def permanentEntropyEntry (a p : ℝ) : ℝ :=
  p * Real.log (a / p) + (1 - p) * Real.log (1 - p)

theorem one_sub_mul_log_lower (p : ℝ) (hp : p ≤ 1) : -p ≤ (1 - p) * Real.log (1 - p) := by
  have h := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hp)
  rw [Real.negMulLog_eq_neg] at h
  linarith

@[simp] theorem permanentEntropyEntry_zero (a : ℝ) : permanentEntropyEntry a 0 = 0 := by
  simp [permanentEntropyEntry]

theorem permanentEntropyEntry_scaled {c p : ℝ} (hp₁ : p ≤ 1) :
    p * (Real.log c - 1) ≤ permanentEntropyEntry (c * p) p := by
  by_cases hp : p = 0
  · simp [hp]
  · unfold permanentEntropyEntry
    rw [mul_div_cancel_right₀ _ hp]
    linarith [one_sub_mul_log_lower p hp₁]

theorem permanentEntropyEntry_lower {a ε p : ℝ} (hε : 0 < ε) (ha : ε ≤ a)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    p * (Real.log ε - 1) ≤ permanentEntropyEntry a p := by
  by_cases hp : p = 0
  · simp [hp]
  · have hpPos : 0 < p := lt_of_le_of_ne hp₀ (Ne.symm hp)
    have hdiv : ε ≤ a / p := (le_div_iff₀ hpPos).mpr (by nlinarith)
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hε hdiv) hp₀
    unfold permanentEntropyEntry
    linarith [one_sub_mul_log_lower p hp₁]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def permanentEntropyFunctional (T P : Profile ι) : ℝ := ∑ i, ∑ j, permanentEntropyEntry (T i j) (P i j)

omit [LinearOrder ι] in
theorem SymmetricStochastic.entry_le_one {P : Profile ι} (hP : SymmetricStochastic P) (i j : ι) :
    P i j ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => P i j)
    (fun j _ => hP.nonneg i j) (Finset.mem_univ j)
  exact h.trans_eq (hP.row_sum i)

theorem sum_diagonal_offDiagonal_weights (P : Profile ι) (hP : SymmetricStochastic P) (A B : ℝ) :
    (∑ i, ∑ j, if i = j then P i i * A else P i j * B) =
      Matrix.trace P * A + ((Fintype.card ι : ℝ) - Matrix.trace P) * B := by
  classical
  have he (i j : ι) : (if i = j then P i i * A else P i j * B) =
      P i j * B + if i = j then P i i * (A - B) else 0 := by
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      ring
    · simp [h]
  have hr (i : ι) : (∑ j, if i = j then P i i * A else P i j * B) =
      B + P i i * (A - B) := by
    simp_rw [he i]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP.row_sum i, one_mul]
    simp
  calc
    _ = ∑ i, (B + P i i * (A - B)) := Finset.sum_congr rfl (fun i _ => hr i)
    _ = (Fintype.card ι : ℝ) * B + Matrix.trace P * (A - B) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp [Matrix.trace, Matrix.diag]
    _ = _ := by ring

theorem permanentEntropyFunctional_lower (T P : Profile ι) (hP : SymmetricStochastic P)
    (A B : ℝ)
    (hdiag : ∀ i, P i i * A ≤ permanentEntropyEntry (T i i) (P i i))
    (hoff : ∀ i j, i ≠ j → P i j * B ≤ permanentEntropyEntry (T i j) (P i j)) :
    Matrix.trace P * A + ((Fintype.card ι : ℝ) - Matrix.trace P) * B ≤
      permanentEntropyFunctional T P := by
  rw [← sum_diagonal_offDiagonal_weights P hP A B]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with he
  · subst j
    exact hdiag i
  · exact hoff i j he

theorem trial_permanentEntropyFunctional_lower (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (good : Finset ι)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hrow : ∀ i ∈ good, ∑ j, S i j ≤ c) :
    let P := diagonalCompletion (trialOffDiagonal S good c)
    Matrix.trace P * (Real.log ε - 1) +
      ((Fintype.card ι : ℝ) - Matrix.trace P) * (Real.log c - 1) ≤
        permanentEntropyFunctional (addDiagonal S (fun _ => ε)) P := by
  dsimp only
  let P := diagonalCompletion (trialOffDiagonal S good c)
  have hP : SymmetricStochastic P := trial_matrix_stochastic S hS hsym good hc hrow
  apply permanentEntropyFunctional_lower _ P hP
  · intro i
    apply permanentEntropyEntry_lower hε _ (hP.nonneg i i) (hP.entry_le_one i i)
    simp only [addDiagonal, ite_true]
    linarith [hS i i]
  · intro i j hij
    by_cases hz : P i j = 0
    · simp [hz]
    · have he : addDiagonal S (fun _ => ε) i j = c * P i j := by
        have hpform : P i j = trialOffDiagonal S good c i j := by
          simp [P, diagonalCompletion, Matrix.diagonal_apply_ne _ hij]
        have hg : i ∈ good ∧ j ∈ good ∧ i ≠ j := by
          by_contra hn
          exact hz (by rw [hpform]; simp [trialOffDiagonal, hn])
        have htrial : trialOffDiagonal S good c i j = S i j / c := ite_eq_left hg
        rw [addDiagonal_offDiag S _ i j hij, hpform, htrial]
        field_simp
      rw [he]
      exact permanentEntropyEntry_scaled (hP.entry_le_one i j)

end EllipticLaw
