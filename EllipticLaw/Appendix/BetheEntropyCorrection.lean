module

public import EllipticLaw.Appendix.PermanentEntropy
public import EllipticLaw.Appendix.CoarsePermanentTheorem
public import EllipticLaw.Model

/-! # The exact error between coarse and Bethe permanent entropy

For a stochastic trial matrix the error is nonnegative and at most the sum
of the squared entries. It is therefore `o(N)` when the largest entry vanishes.
This quantifies why the proved coarse capacity estimate suffices in Section 3.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem one_sub_mul_log_upper {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * Real.log (1 - p) ≤ -p + p ^ 2 := by
  by_cases hp : p = 1
  · simp [hp]
  · have hlt : p < 1 := lt_of_le_of_ne hp1 hp
    have hpos : 0 < 1 - p := by linarith
    have hh := Real.log_le_sub_one_of_pos hpos
    have hm := mul_le_mul_of_nonneg_left hh hpos.le
    nlinarith

def permanentEntropyCorrection {ι : Type*} [Fintype ι] (Q : Profile ι) : ℝ :=
  ∑ i, ∑ j, ((1 - Q i j) * Real.log (1 - Q i j) + Q i j)

theorem permanentEntropyCorrection_nonneg {ι : Type*} [Fintype ι]
    (Q : Profile ι) (hQ : SymmetricStochastic Q) : 0 ≤ permanentEntropyCorrection Q := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have hh := one_sub_mul_log_lower (Q i j) (hQ.entry_le_one i j)
  linarith

theorem permanentEntropyCorrection_le_square_sum {ι : Type*} [Fintype ι]
    (Q : Profile ι) (hQ : SymmetricStochastic Q) :
    permanentEntropyCorrection Q ≤ ∑ i, ∑ j, Q i j ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hh := one_sub_mul_log_upper (hQ.nonneg i j) (hQ.entry_le_one i j)
  linarith

theorem stochastic_square_sum_le_max_entry {ι : Type*} [Fintype ι]
    (Q : Profile ι) (hQ : SymmetricStochastic Q) {ε : ℝ}
    (hε : ∀ i j, Q i j ≤ ε) :
    (∑ i, ∑ j, Q i j ^ 2) ≤ (Fintype.card ι : ℝ) * ε := by
  calc
    _ ≤ ∑ i, ∑ j, ε * Q i j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      nlinarith [mul_le_mul_of_nonneg_right (hε i j) (hQ.nonneg i j)]
    _ = _ := by
      simp only [← Finset.mul_sum, hQ.row_sum, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]

theorem permanentEntropyCorrection_le_max_entry {ι : Type*} [Fintype ι]
    (Q : Profile ι) (hQ : SymmetricStochastic Q) {ε : ℝ}
    (hε : ∀ i j, Q i j ≤ ε) :
    permanentEntropyCorrection Q ≤ (Fintype.card ι : ℝ) * ε :=
  (permanentEntropyCorrection_le_square_sum Q hQ).trans (stochastic_square_sum_le_max_entry Q hQ hε)

theorem permanentEntropyFunctional_eq_coarse_add_correction {ι : Type*} [Fintype ι]
    (A Q : Profile ι) (hQ : SymmetricStochastic Q) :
    permanentEntropyFunctional A Q = coarsePermanentEntropy A Q + permanentEntropyCorrection Q := by
  have hsum : (∑ i, ∑ j, Q i j) = (Fintype.card ι : ℝ) := by simp_rw [hQ.row_sum]; simp
  unfold permanentEntropyFunctional permanentEntropyEntry coarsePermanentEntropy permanentEntropyCorrection
  simp_rw [Finset.sum_add_distrib]
  rw [hsum]
  ring

theorem permanentEntropyFunctional_coarse_bounds {ι : Type*} [Fintype ι]
    (A Q : Profile ι) (hQ : SymmetricStochastic Q) {ε : ℝ}
    (hε : ∀ i j, Q i j ≤ ε) :
    coarsePermanentEntropy A Q ≤ permanentEntropyFunctional A Q ∧
      permanentEntropyFunctional A Q ≤ coarsePermanentEntropy A Q + (Fintype.card ι : ℝ) * ε := by
  rw [permanentEntropyFunctional_eq_coarse_add_correction A Q hQ]
  constructor
  · linarith [permanentEntropyCorrection_nonneg Q hQ]
  · linarith [permanentEntropyCorrection_le_max_entry Q hQ hε]

theorem supported_permanent_bethe_error_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    (A Q : Profile ι) (hA : ∀ i j, 0 ≤ A i j) (hQ : SymmetricStochastic Q)
    (hsupp : ∀ i j, A i j = 0 → Q i j = 0) {ε : ℝ}
    (hε : ∀ i j, Q i j ≤ ε) :
    permanentEntropyFunctional A Q - (Fintype.card ι : ℝ) * ε ≤ Real.log (Matrix.permanent A) := by
  have hc := supported_coarse_permanent_lower A Q hA hQ hsupp
  have he := (permanentEntropyFunctional_coarse_bounds A Q hQ hε).2
  linarith

theorem profile_normalized_entropyCorrection_tendsto (S : ProfileSequence) :
    Tendsto (fun n => permanentEntropyCorrection (S.S n) / (n + 1 : ℕ)) atTop (nhds 0) := by
  apply squeeze_zero (fun n => div_nonneg (permanentEntropyCorrection_nonneg _ (S.stochastic n)) (by positivity))
    (fun n => ?_) S.vanishing
  have hh := permanentEntropyCorrection_le_max_entry (S.S n) (S.stochastic n) (S.entry_le n)
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  apply (div_le_iff₀ hn).mpr
  simpa only [Fintype.card_fin, mul_comm] using hh

end EllipticLaw
