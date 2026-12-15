module

public import EllipticLaw.Appendix.GoodSubsetAsymptotics

/-! # Appendix A.2: vanishing logarithmic costs of the repair parameters -/

@[expose] public section

noncomputable section
open Filter

namespace EllipticLaw

theorem ProfileSequence.epsilon_abs_log_tendsto (S : ProfileSequence) :
    Tendsto (fun n => S.epsilon n * |Real.log (S.epsilon n)|) atTop (nhds 0) := by
  have h : Tendsto (fun n => S.epsilon n * Real.log (S.epsilon n)) atTop (nhds 0) := by
    simpa only [Function.comp_def, zero_mul] using Real.continuous_mul_log.continuousAt.tendsto.comp S.vanishing
  have he (n : ℕ) : |S.epsilon n * Real.log (S.epsilon n)| =
      S.epsilon n * |Real.log (S.epsilon n)| := by
    rw [abs_mul, abs_of_nonneg (S.epsilon_nonneg n)]
  simpa only [he, abs_zero] using h.abs

theorem ProfileSequence.subsetTolerance_abs_log_tendsto (S : ProfileSequence) :
    Tendsto (fun n => subsetTolerance (S.epsilon n) * |Real.log (S.epsilon n)|) atTop (nhds 0) := by
  have h : Tendsto (fun n => subsetTolerance (S.epsilon n) * Real.log (subsetTolerance (S.epsilon n)))
      atTop (nhds 0) := by
    simpa only [Function.comp_def, zero_mul] using Real.continuous_mul_log.continuousAt.tendsto.comp S.subsetTolerance_tendsto
  have he (n : ℕ) : subsetTolerance (S.epsilon n) * |Real.log (S.epsilon n)| =
      4 * |subsetTolerance (S.epsilon n) * Real.log (subsetTolerance (S.epsilon n))| := by
    have hlog : Real.log (S.epsilon n) = 4 * Real.log (subsetTolerance (S.epsilon n)) := by
      have hx := congrArg Real.log (subsetTolerance_fourth (S.epsilon_nonneg n))
      simpa only [Real.log_pow, Nat.cast_ofNat] using hx.symm
    rw [hlog, abs_mul, abs_mul, abs_of_nonneg (subsetTolerance_nonneg _)]
    norm_num
    ring
  simp_rw [he]
  simpa only [abs_zero, mul_zero] using h.abs.const_mul 4

theorem ProfileSequence.repairParameter_log_cost_tendsto (S : ProfileSequence) :
    Tendsto (fun n => (2 * subsetTolerance (S.epsilon n) + S.epsilon n) *
      |Real.log (S.epsilon n)|) atTop (nhds 0) := by
  have h := (S.subsetTolerance_abs_log_tendsto.const_mul 2).add S.epsilon_abs_log_tendsto
  simpa only [mul_add, add_mul, mul_assoc, mul_zero, zero_add] using h

end EllipticLaw
