module

public import EllipticLaw.Appendix.CycleComparison
public import EllipticLaw.Obligations

/-!
# Proposition 3.1: asymptotic comparison with the Gaussian reference partition

This is the actual pair-law second moment, not a conditional numerical model.
The exact cycle expansion, uniform matching deletion, short-cycle trace bound,
and long-cycle count give an error `C(k,z) epsilon_N + B/k` after normalization.
Taking dimension to infinity and then the cutoff proves (3.3).
-/

@[expose] public section

noncomputable section
open scoped BigOperators
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ProfileSequence.epsilon_nonneg (S : ProfileSequence) (n : ℕ) : 0 ≤ S.epsilon n :=
  (S.stochastic n).nonneg 0 0 |>.trans (S.entry_le n 0 0)

theorem normalized_log_secondMoment_comparison_bound (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau = (P.rho : ℂ))
    {z : ℂ} (hz : z ∉ focalSegment P.rho) (n : ℕ) {k : ℕ} (hk : 0 < k) :
    |(Real.log (secondMoment (sampleMeasure P D (n + 1)) (reciprocalMatrix P D (S.S n)) z) -
      Real.log (matchingPartition (S.S n) (P.rho : ℂ) z)) / (n + 1 : ℝ)| ≤
      shortCycleCoefficient P (matchingDeletionScale P.rho z) k * S.epsilon n +
        pairCycleLogBound P / k := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h := log_secondMoment_comparison_bound P D (S.S n) (S.stochastic n)
    (S.epsilon_nonneg n) (S.entry_le n) hτ hz hk
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [abs_div, abs_of_pos hn]
  apply (div_le_div_of_nonneg_right h hn.le).trans_eq
  field_simp

/-- The asymptotic comparison (3.3) in rotated coordinates. -/
theorem gaussianReduction (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) :
    Obligations.GaussianReduction P D S := by
  intro hτ z hz
  let e (n : ℕ) :=
    (Real.log (secondMoment (sampleMeasure P D (n + 1)) (reciprocalMatrix P D (S.S n)) z) -
      Real.log (matchingPartition (S.S n) (P.rho : ℂ) z)) / (n + 1 : ℝ)
  have habs : Tendsto (fun n => |e n|) atTop (nhds 0) := by
    apply approximation_transfer
      (em := fun m n => shortCycleCoefficient P (matchingDeletionScale P.rho z) (m + 1) * S.epsilon n)
      (δ := fun m => pairCycleLogBound P / (m + 1 : ℝ))
      (fun _ => abs_nonneg _)
    · intro m n
      have h := normalized_log_secondMoment_comparison_bound P D S hτ hz n
        (k := m + 1) (Nat.succ_pos _)
      simp only [Nat.cast_add, Nat.cast_one] at h
      exact h.trans_eq (add_comm _ _)
    · intro m
      simpa using S.vanishing.const_mul (shortCycleCoefficient P (matchingDeletionScale P.rho z) (m + 1))
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (pairCycleLogBound P)
      simpa only [mul_one_div, mul_zero] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp habs) ε hε] with n hn
  simpa only [Real.dist_eq, sub_zero, abs_abs] using hn

end EllipticLaw
