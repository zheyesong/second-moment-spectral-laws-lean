module

public import EllipticLaw.Appendix.BetaMomentLaw

/-! # The beta square law underlying the semicircle measure

Beta(1/2,3/2) has moments Catalan(n)/4^n. Taking a symmetric signed square root
and multiplying by two gives the variance-one semicircle comparison measure.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem catalan_succ_multiplicative_real (n : ℕ) :
    (n + 2 : ℝ) * (catalan (n + 1) : ℝ) = 2 * (2 * n + 1 : ℝ) * (catalan n : ℝ) := by
  have hnext : (n + 2 : ℝ) * (catalan (n + 1) : ℝ) = (Nat.centralBinom (n + 1) : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (n + 1)
  have hprev : (n + 1 : ℝ) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hrec : (n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * n + 1 : ℝ) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  apply mul_left_cancel₀ (show (n + 1 : ℝ) ≠ 0 by positivity)
  rw [mul_assoc, hnext, hrec, ← hprev]
  ring

def semicircleSquareLaw : Measure ℝ := betaMeasure (1 / 2) (3 / 2)

instance semicircleSquareLaw_probability : IsProbabilityMeasure semicircleSquareLaw :=
  isProbabilityMeasureBeta (by norm_num) (by norm_num)

theorem ae_semicircleSquareLaw_mem_Ioo : ∀ᵐ x ∂semicircleSquareLaw, x ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_betaMeasure_mem_Ioo _ _

theorem semicircleSquareLaw_power_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) semicircleSquareLaw :=
  betaMeasure_power_integrable (by norm_num) (by norm_num) n

theorem semicircleSquareLaw_moment_succ (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 1) ∂semicircleSquareLaw) =
      ((1 / 2 : ℝ) + n) / (2 + n) * ∫ x : ℝ, x ^ n ∂semicircleSquareLaw := by
  have hh := integral_betaMeasure_power_succ (α := (1 / 2 : ℝ)) (β := (3 / 2 : ℝ))
    (by norm_num) (by norm_num) n
  simpa only [semicircleSquareLaw, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num] using! hh

theorem semicircleSquareLaw_moment (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂semicircleSquareLaw) = (catalan n : ℝ) / (4 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [semicircleSquareLaw_moment_succ, ih]
    have hrec : (catalan (n + 1) : ℝ) =
        2 * (2 * n + 1 : ℝ) * (catalan n : ℝ) / (n + 2 : ℝ) := by
      apply (eq_div_iff (by positivity : (n + 2 : ℝ) ≠ 0)).mpr
      simpa only [mul_comm] using! catalan_succ_multiplicative_real n
    rw [hrec, pow_succ]
    field_simp
    ring

end EllipticLaw
