module

public import EllipticLaw.Appendix.CoarsePermanentTheorem
public import EllipticLaw.Appendix.InducedTrial

/-! # The concrete trial permanent estimate without a permanent hypothesis -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def coarsePermanentEntry (a p : ℝ) : ℝ := p*(Real.log (a/p)-1)

@[simp] theorem coarsePermanentEntry_zero (a : ℝ) : coarsePermanentEntry a 0 = 0 := by
  simp [coarsePermanentEntry]

theorem coarsePermanentEntry_scaled (c p : ℝ) :
    coarsePermanentEntry (c*p) p = p*(Real.log c-1) := by
  by_cases hp : p = 0
  · simp [hp]
  · simp [coarsePermanentEntry, mul_div_cancel_right₀ c hp]

theorem coarsePermanentEntry_lower {a ε p : ℝ} (hε : 0 < ε) (ha : ε ≤ a)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p*(Real.log ε-1) ≤ coarsePermanentEntry a p := by
  by_cases he : p = 0
  · simp [he]
  · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm he)
    have hdiv : ε ≤ a/p := (le_div_iff₀ hppos).mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.log_le_log hε hdiv) 1) hp0

theorem coarsePermanentEntropy_eq_sum {ι : Type*} [Fintype ι]
    (A Q : Profile ι) (hQ : SymmetricStochastic Q) :
    coarsePermanentEntropy A Q = ∑ i, ∑ j, coarsePermanentEntry (A i j) (Q i j) := by
  unfold coarsePermanentEntropy coarsePermanentEntry
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  congr 1
  simp_rw [hQ.row_sum]
  simp

theorem coarsePermanentEntropy_diagonal_offDiagonal_lower {ι : Type*}
    [Fintype ι] [LinearOrder ι] (T Q : Profile ι) (hQ : SymmetricStochastic Q) (a b : ℝ)
    (hdiag : ∀ i, Q i i*a ≤ coarsePermanentEntry (T i i) (Q i i))
    (hoff : ∀ i j, i ≠ j → Q i j*b ≤ coarsePermanentEntry (T i j) (Q i j)) :
    Matrix.trace Q*a+((Fintype.card ι:ℝ)-Matrix.trace Q)*b ≤ coarsePermanentEntropy T Q := by
  rw [coarsePermanentEntropy_eq_sum T Q hQ, ← sum_diagonal_offDiagonal_weights Q hQ a b]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with he
  · subst j
    exact hdiag i
  · exact hoff i j he

theorem trial_coarsePermanentEntropy_lower {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (good : Finset ι) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hrow : ∀ i ∈ good, ∑ j, S i j ≤ c) :
    let Q := diagonalCompletion (trialOffDiagonal S good c)
    Matrix.trace Q*(Real.log ε-1)+
      ((Fintype.card ι:ℝ)-Matrix.trace Q)*(Real.log c-1) ≤
      coarsePermanentEntropy (addDiagonal S (fun _ => ε)) Q := by
  dsimp only
  let Q := diagonalCompletion (trialOffDiagonal S good c)
  have hQ : SymmetricStochastic Q := trial_matrix_stochastic S hS hsym good hc hrow
  apply coarsePermanentEntropy_diagonal_offDiagonal_lower _ Q hQ
  · intro i
    apply coarsePermanentEntry_lower hε _ (hQ.nonneg i i) (hQ.entry_le_one i i)
    simp only [addDiagonal, ite_true]
    linarith [hS i i]
  · intro i j hij
    by_cases hz : Q i j = 0
    · simp [hz]
    · have he : addDiagonal S (fun _ => ε) i j = c*Q i j := by
        have hqform : Q i j = trialOffDiagonal S good c i j := by
          simp [Q, diagonalCompletion, Matrix.diagonal_apply_ne _ hij]
        have hg : i ∈ good ∧ j ∈ good ∧ i ≠ j := by
          by_contra hn
          exact hz (by rw [hqform]; simp [trialOffDiagonal, hn])
        have htrial : trialOffDiagonal S good c i j = S i j/c := ite_eq_left hg
        rw [addDiagonal_offDiag S _ i j hij, hqform, htrial]
        field_simp
      rw [he, coarsePermanentEntry_scaled]

set_option maxHeartbeats 1000000 in
theorem inducedTrial_coarse_entropy_lower {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Profile ι) (hS : SymmetricStochastic S)
    (t δ ε : ℝ) (hε : 0 < ε) (hc : 0 < t+δ+ε) (I : Finset ι) :
    Matrix.trace (inducedTrial S t δ ε I)*(Real.log ε-1)+
      ((I.card:ℝ)-Matrix.trace (inducedTrial S t δ ε I))*(Real.log (t+δ+ε)-1) ≤
      coarsePermanentEntropy (addDiagonal (inducedProfile S I) (fun _ => ε))
        (inducedTrial S t δ ε I) := by
  have hh := trial_coarsePermanentEntropy_lower (inducedProfile S I)
    (inducedProfile_nonneg S hS.nonneg I) (inducedProfile_symmetric S hS.symmetric I)
    (inducedGoodRows S t δ I) (c := t+δ+ε) (ε := ε) hc hε
    (fun i hi => (induced_good_row_upper S t δ I i hi).trans (by linarith))
  simp only [Fintype.card_coe] at hh
  unfold inducedTrial
  convert! hh using 1 <;> congr!

end EllipticLaw
