module

public import EllipticLaw.Appendix.InducedTrial
public import EllipticLaw.Appendix.RepairErrorParameters

/-! # Appendix A.2: the trial diagonal penalty is uniformly `o(N)` -/

@[expose] public section

noncomputable section
open scoped BigOperators
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def trialMassScale (t ε : ℝ) : ℝ :=
  subsetTolerance ε + (2 * (subsetTolerance ε + ε) + subsetTolerance ε) /
    (t + subsetTolerance ε + ε)

theorem trialMassScale_tendsto (S : ProfileSequence) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => trialMassScale t (S.epsilon n)) atTop (nhds 0) := by
  have hδ := S.subsetTolerance_tendsto
  have hden : Tendsto (fun n => t + subsetTolerance (S.epsilon n) + S.epsilon n) atTop (nhds t) := by
    simpa using (tendsto_const_nhds.add hδ).add S.vanishing
  have hnum : Tendsto (fun n => 2 * (subsetTolerance (S.epsilon n) + S.epsilon n) +
      subsetTolerance (S.epsilon n)) atTop (nhds 0) := by
    simpa using ((hδ.add S.vanishing).const_mul 2).add hδ
  have h := hδ.add (hnum.div hden ht.ne')
  simp only [zero_div, zero_add] at h
  exact h.congr' (Filter.Eventually.of_forall (fun _ => rfl))

theorem trialMassScale_abs_log_tendsto (S : ProfileSequence) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => trialMassScale t (S.epsilon n) * |Real.log (S.epsilon n)|) atTop (nhds 0) := by
  have hδ := S.subsetTolerance_abs_log_tendsto
  have hε := S.epsilon_abs_log_tendsto
  have hden : Tendsto (fun n => t + subsetTolerance (S.epsilon n) + S.epsilon n) atTop (nhds t) := by
    simpa using (tendsto_const_nhds.add S.subsetTolerance_tendsto).add S.vanishing
  have hnum : Tendsto (fun n => 2 * (subsetTolerance (S.epsilon n) * |Real.log (S.epsilon n)| +
      S.epsilon n * |Real.log (S.epsilon n)|) + subsetTolerance (S.epsilon n) * |Real.log (S.epsilon n)|)
      atTop (nhds 0) := by
    simpa using ((hδ.add hε).const_mul 2).add hδ
  have h := hδ.add (hnum.div hden ht.ne')
  simp only [zero_div, zero_add] at h
  exact h.congr' (Filter.Eventually.of_forall (fun n => by dsimp [trialMassScale]; ring))

theorem goodComplement_trial_trace_bounds (S : ProfileSequence) (p : unitInterval)
    (hp₁ : (p : ℝ) < 1) (n : ℕ) (J : Finset (Fin (n + 1)))
    (hJ : J ∈ goodSubsetFamily (S.S n) p (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    0 ≤ Matrix.trace (inducedTrial (S.S n) (1 - p) (subsetTolerance (S.epsilon n)) (S.epsilon n) Jᶜ) /
        (n + 1 : ℝ) ∧
    Matrix.trace (inducedTrial (S.S n) (1 - p) (subsetTolerance (S.epsilon n)) (S.epsilon n) Jᶜ) /
        (n + 1 : ℝ) ≤ trialMassScale (1 - p) (S.epsilon n) := by
  have hc : 0 < 1 - (p : ℝ) + subsetTolerance (S.epsilon n) + S.epsilon n :=
    by linarith [subsetTolerance_nonneg (S.epsilon n), S.epsilon_pos n]
  have hP := inducedTrial_stochastic (S.S n) (S.stochastic n) (1 - p)
    (subsetTolerance (S.epsilon n)) (S.epsilon n) (S.epsilon_nonneg n) hc Jᶜ
  have htrace : 0 ≤ Matrix.trace
      (inducedTrial (S.S n) (1 - p) (subsetTolerance (S.epsilon n)) (S.epsilon n) Jᶜ) :=
    Finset.sum_nonneg (fun i _ => hP.nonneg i i)
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨div_nonneg htrace hn.le, ?_⟩
  apply (div_le_iff₀ hn).mpr
  have h := goodComplement_inducedTrial_diagonal_mass (S.S n) (S.stochastic n) p hp₁
    (subsetTolerance_nonneg _) (S.epsilon_pos n) (fun i => S.entry_le n i i) J hJ
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, trialMassScale, mul_comm] using h

theorem goodComplement_trial_trace_abs_log_tendsto (S : ProfileSequence) (p : unitInterval)
    (hp₁ : (p : ℝ) < 1) (J : (n : ℕ) → Finset (Fin (n + 1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    Tendsto (fun n =>
      (Matrix.trace (inducedTrial (S.S n) (1 - p) (subsetTolerance (S.epsilon n)) (S.epsilon n) (J n)ᶜ) /
        (n + 1 : ℝ)) * |Real.log (S.epsilon n)|) atTop (nhds 0) := by
  apply squeeze_zero' _ _ (trialMassScale_abs_log_tendsto S (sub_pos.mpr hp₁))
  · filter_upwards [hJ] with n hn
    exact mul_nonneg (goodComplement_trial_trace_bounds S p hp₁ n (J n) hn).1 (abs_nonneg _)
  · filter_upwards [hJ] with n hn
    exact mul_le_mul_of_nonneg_right (goodComplement_trial_trace_bounds S p hp₁ n (J n) hn).2 (abs_nonneg _)

end EllipticLaw
