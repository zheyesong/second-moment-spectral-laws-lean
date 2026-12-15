module

public import EllipticLaw.Appendix.ChebyshevLogSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integration of the logarithmic Chebyshev series -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem norm_complex_power_div_nat_le (r : ℂ) (n : ℕ) :
    ‖r ^ n / (n : ℂ)‖ ≤ ‖r‖ ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast Nat.le_add_left 1 n)

theorem norm_Chebyshev_log_term_le (r : ℂ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖-2 * (r ^ n / (n : ℂ)).re * (Chebyshev.T ℝ n).eval x‖ ≤ 2 * ‖r‖ ^ n := by
  calc
    _ = 2 * |(r ^ n / (n : ℂ)).re| * |(Chebyshev.T ℝ n).eval x| := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      norm_num
    _ ≤ 2 * ‖r ^ n / (n : ℂ)‖ * 1 := by
      gcongr
      · exact Complex.abs_re_le_norm _
      · exact abs_Chebyshev_T_le_one hx n
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (norm_complex_power_div_nat_le r n) (by norm_num)

theorem integral_Chebyshev_log_term (r : ℂ) (n : ℕ) :
    (∫ x, -2 * (r ^ n / (n : ℂ)).re * (Chebyshev.T ℝ n).eval x ∂unitSemicircleMeasure) =
      if n = 2 then (r ^ 2).re / 2 else 0 := by
  rw [integral_const_mul, integral_unitSemicircle_Chebyshev]
  by_cases hn0 : n = 0
  · subst n
    simp
  · rw [ite_eq_right hn0]
    by_cases hn2 : n = 2
    · subst n
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [Complex.div_re, Complex.natCast_re, Complex.natCast_im, mul_zero]
      norm_num [Complex.normSq_apply]
      ring
    · rw [ite_eq_right hn2, ite_eq_right hn2, mul_zero]

theorem integral_unitSemicircle_log_kernel {r : ℂ} (hr : ‖r‖ < 1) :
    (∫ x : ℝ, Real.log ‖1 - 2 * (x : ℂ) * r + r ^ 2‖ ∂unitSemicircleMeasure) =
      (r ^ 2).re / 2 := by
  have hh := hasSum_integral_of_dominated_convergence
    (μ := unitSemicircleMeasure)
    (F := fun (n : ℕ) (x : ℝ) => -2 * (r ^ n / (n : ℂ)).re * (Chebyshev.T ℝ n).eval x)
    (f := fun x => Real.log ‖1 - 2 * (x : ℂ) * r + r ^ 2‖)
    (fun n _ => 2 * ‖r‖ ^ n)
    (fun n => (by fun_prop : Measurable (fun x : ℝ =>
      -2 * (r ^ n / (n : ℂ)).re * (Chebyshev.T ℝ n).eval x)).aestronglyMeasurable)
    (fun n => ae_unitSemicircle_mem_Icc.mono (fun x hx => norm_Chebyshev_log_term_le r n hx))
    (ae_of_all _ (fun _ => (summable_geometric_of_lt_one (norm_nonneg r) hr).mul_left 2))
    (integrable_const _)
    (ae_unitSemicircle_mem_Icc.mono (fun x hx => hasSum_Chebyshev_log_kernel hr hx))
  simp_rw [integral_Chebyshev_log_term] at hh
  exact hh.unique (hasSum_ite_eq 2 ((r ^ 2).re / 2))

end EllipticLaw
