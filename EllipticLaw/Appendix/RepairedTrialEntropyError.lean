module

public import EllipticLaw.Appendix.BetheEntropyCorrection
public import EllipticLaw.Appendix.TrialMatrixSupport
public import EllipticLaw.Appendix.InducedTrialAsymptotics

/-! # Bethe error for repaired trials with possibly large diagonal entries

Small off-diagonal entries and small total diagonal mass suffice for a
vanishing normalized entropy correction. Individual diagonal entries may be one.
-/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem stochastic_square_sum_le_offDiagonal_and_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Profile ι) (hQ : SymmetricStochastic Q) {ε : ℝ} (hε : 0 ≤ ε)
    (hoff : ∀ i j, i ≠ j → Q i j ≤ ε) :
    (∑ i, ∑ j, Q i j ^ 2) ≤ (Fintype.card ι : ℝ) * ε + Matrix.trace Q := by
  have hr (i : ι) : (∑ j, Q i j ^ 2) ≤ ε + Q i i := by
    calc
      _ ≤ ∑ j, (ε * Q i j + if j = i then Q i i else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hij : j = i
        · subst j
          simp only [ite_true]
          nlinarith [hQ.nonneg i i, hQ.entry_le_one i i, mul_nonneg hε (hQ.nonneg i i)]
        · simp only [hij, ite_false, add_zero]
          nlinarith [mul_le_mul_of_nonneg_right (hoff i j (Ne.symm hij)) (hQ.nonneg i j)]
      _ = ε + Q i i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hQ.row_sum, mul_one]
        simp
  calc
    _ ≤ ∑ i, (ε + Q i i) := Finset.sum_le_sum (fun i _ => hr i)
    _ = _ := by simp [Finset.sum_add_distrib, Matrix.trace, Matrix.diag]

theorem permanentEntropyCorrection_le_offDiagonal_and_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Profile ι) (hQ : SymmetricStochastic Q) {ε : ℝ} (hε : 0 ≤ ε)
    (hoff : ∀ i j, i ≠ j → Q i j ≤ ε) :
    permanentEntropyCorrection Q ≤ (Fintype.card ι : ℝ) * ε + Matrix.trace Q :=
  (permanentEntropyCorrection_le_square_sum Q hQ).trans
    (stochastic_square_sum_le_offDiagonal_and_trace Q hQ hε hoff)

theorem supported_permanent_bethe_trace_error_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    (A Q : Profile ι) (hA : ∀ i j, 0 ≤ A i j) (hQ : SymmetricStochastic Q)
    (hsupp : ∀ i j, A i j = 0 → Q i j = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hoff : ∀ i j, i ≠ j → Q i j ≤ ε) :
    permanentEntropyFunctional A Q - ((Fintype.card ι : ℝ) * ε + Matrix.trace Q) ≤
      Real.log (Matrix.permanent A) := by
  have hc := supported_coarse_permanent_lower A Q hA hQ hsupp
  have he := permanentEntropyCorrection_le_offDiagonal_and_trace Q hQ hε hoff
  rw [permanentEntropyFunctional_eq_coarse_add_correction A Q hQ]
  linarith

theorem normalized_entropyCorrection_tendsto_of_offDiagonal_and_trace
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (Q : (n : ℕ) → Profile (ι n)) (hQ : ∀ n, SymmetricStochastic (Q n))
    (a ε : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hε : ∀ n, 0 ≤ ε n)
    (hcard : ∀ n, (Fintype.card (ι n) : ℝ) ≤ a n)
    (hoff : ∀ n i j, i ≠ j → Q n i j ≤ ε n)
    (hlim : Tendsto ε atTop (nhds 0))
    (htrace : Tendsto (fun n => Matrix.trace (Q n) / a n) atTop (nhds 0)) :
    Tendsto (fun n => permanentEntropyCorrection (Q n) / a n) atTop (nhds 0) := by
  have hu : Tendsto (fun n => ε n + Matrix.trace (Q n) / a n) atTop (nhds 0) := by
    simpa only [zero_add] using hlim.add htrace
  apply squeeze_zero
    (fun n => div_nonneg (permanentEntropyCorrection_nonneg _ (hQ n)) (ha n).le) ?_ hu
  intro n
  have hh := permanentEntropyCorrection_le_offDiagonal_and_trace (Q n) (hQ n) (hε n) (hoff n)
  have hcardε := mul_le_mul_of_nonneg_right (hcard n) (hε n)
  calc
    _ ≤ (a n * ε n + Matrix.trace (Q n)) / a n := by
      apply div_le_div_of_nonneg_right _ (ha n).le
      linarith
    _ = _ := by field_simp [(ha n).ne']

theorem repaired_trial_offDiagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Profile ι) (good : Finset ι) {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε)
    (hentry : ∀ i j, S i j ≤ ε) (i j : ι) (hij : i ≠ j) :
    diagonalCompletion (trialOffDiagonal S good c) i j ≤ ε / c := by
  simp only [diagonalCompletion, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero]
  unfold trialOffDiagonal
  split_ifs
  · exact div_le_div_of_nonneg_right (hentry i j) hc.le
  · exact div_nonneg hε hc.le

theorem repaired_trial_entropyCorrection_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (good : Finset ι) {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε)
    (hrow : ∀ i ∈ good, ∑ j, S i j ≤ c) (hentry : ∀ i j, S i j ≤ ε) :
    permanentEntropyCorrection (diagonalCompletion (trialOffDiagonal S good c)) ≤
      (Fintype.card ι : ℝ) * (ε / c) + Matrix.trace (diagonalCompletion (trialOffDiagonal S good c)) := by
  apply permanentEntropyCorrection_le_offDiagonal_and_trace _
    (trial_matrix_stochastic S hS hsym good hc hrow) (div_nonneg hε hc.le)
  exact repaired_trial_offDiagonal_le S good hc hε hentry

theorem supported_trial_entropyCorrection_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hcol : ∀ j, ∑ i, S i j ≤ 1)
    (good : Finset ι) (t δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hc : 0 < t + δ + ε)
    (hrowLower : ∀ i ∈ good, t - δ ≤ ∑ j, S i j)
    (hrowUpper : ∀ i ∈ good, ∑ j, S i j ≤ t + δ)
    (hentry : ∀ i j, S i j ≤ ε) :
    permanentEntropyCorrection (diagonalCompletion (trialOffDiagonal S good (t + δ + ε))) ≤
      (Fintype.card ι : ℝ) * (ε / (t + δ + ε)) + (goodᶜ.card : ℝ) +
        (2 * (Fintype.card ι : ℝ) * (δ + ε) + goodᶜ.card) / (t + δ + ε) := by
  have hprop := supported_trial_properties S hS hsym hcol good t δ ε hδ hε hc
    hrowLower hrowUpper (fun i => hentry i i)
  have hh := repaired_trial_entropyCorrection_bound S hS hsym good hc hε.le
    (fun i hi => (hrowUpper i hi).trans (by linarith)) hentry
  linarith [hprop.2.2]

theorem inducedTrial_offDiagonal_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Profile ι) (t δ ε : ℝ) (I : Finset ι) (hε : 0 ≤ ε)
    (hc : 0 < t + δ + ε) (hentry : ∀ i j, S i j ≤ ε)
    (i j : I) (hij : i ≠ j) :
    inducedTrial S t δ ε I i j ≤ ε / (t + δ + ε) := by
  exact repaired_trial_offDiagonal_le (inducedProfile S I) (inducedGoodRows S t δ I)
    hc hε (fun i j => hentry i j) i j hij

theorem goodComplement_normalized_entropyCorrection_tendsto (S : ProfileSequence)
    (p : unitInterval) (hp : (p : ℝ) < 1) (J : (n : ℕ) → Finset (Fin (n + 1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    Tendsto (fun n => permanentEntropyCorrection
      (inducedTrial (S.S n) (1 - p) (subsetTolerance (S.epsilon n)) (S.epsilon n) (J n)ᶜ) /
        (n + 1 : ℝ)) atTop (nhds 0) := by
  let Q : (n : ℕ) → Profile {i : Fin (n + 1) // i ∈ (J n)ᶜ} := fun n =>
    inducedTrial (S.S n) (1 - p) (subsetTolerance (S.epsilon n)) (S.epsilon n) (J n)ᶜ
  let c : ℕ → ℝ := fun n => 1 - (p : ℝ) + subsetTolerance (S.epsilon n) + S.epsilon n
  have hc : ∀ n, 0 < c n := by
    intro n
    dsimp [c]
    linarith [subsetTolerance_nonneg (S.epsilon n), S.epsilon_pos n]
  have hQ : ∀ n, SymmetricStochastic (Q n) := fun n =>
    inducedTrial_stochastic _ (S.stochastic n) _ _ _ (S.epsilon_nonneg n) (hc n) _
  have htrace : Tendsto (fun n => Matrix.trace (Q n) / (n + 1 : ℝ)) atTop (nhds 0) := by
    apply squeeze_zero' _ _ (trialMassScale_tendsto S (sub_pos.mpr hp))
    · exact Filter.Eventually.of_forall (fun n => div_nonneg
        (Finset.sum_nonneg (fun i _ => (hQ n).nonneg i i)) (by positivity))
    · filter_upwards [hJ] with n hn
      exact (goodComplement_trial_trace_bounds S p hp n (J n) hn).2
  have hclim : Tendsto c atTop (nhds (1 - (p : ℝ))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add S.subsetTolerance_tendsto).add S.vanishing
  have hlim : Tendsto (fun n => S.epsilon n / c n) atTop (nhds 0) := by
    simpa only [zero_div, Pi.div_apply] using! S.vanishing.div hclim (sub_pos.mpr hp).ne'
  apply normalized_entropyCorrection_tendsto_of_offDiagonal_and_trace Q hQ
    (fun n => (n + 1 : ℝ)) (fun n => S.epsilon n / c n) (fun n => by positivity)
    (fun n => div_nonneg (S.epsilon_nonneg n) (hc n).le) ?_ ?_ hlim htrace
  · intro n
    have hh := Fintype.card_subtype_le (fun i : Fin (n + 1) => i ∈ (J n)ᶜ)
    simp only [Fintype.card_fin] at hh
    exact_mod_cast hh
  · intro n i j hij
    exact inducedTrial_offDiagonal_le _ _ _ _ _ (S.epsilon_nonneg n) (hc n) (S.entry_le n) i j hij

end EllipticLaw
