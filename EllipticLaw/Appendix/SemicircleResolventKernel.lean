module

public import EllipticLaw.Appendix.ChebyshevResolventSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The exact inverse Chebyshev kernel integral under the actual semicircle law -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem unitSemicircle_inverse_kernel_integrable {r : ℂ} (hr : ‖r‖ < 1) :
    Integrable (fun x : ℝ => (1-2*(x:ℂ)*r+r^2)⁻¹) unitSemicircleMeasure := by
  have hc : ContinuousOn (fun x : ℝ => (1-2*(x:ℂ)*r+r^2)⁻¹) (Set.Icc (-1:ℝ) 1) :=
    ContinuousOn.inv₀ (by fun_prop) (fun x hx => Chebyshev_log_kernel_ne_zero hr hx)
  have hi : IntegrableOn (fun x : ℝ => (1-2*(x:ℂ)*r+r^2)⁻¹) (Set.Icc (-1:ℝ) 1) unitSemicircleMeasure := hc.integrableOn_Icc
  change Integrable _ (unitSemicircleMeasure.restrict (Set.Icc (-1:ℝ) 1)) at hi
  rwa [Measure.restrict_eq_self_of_ae_mem ae_unitSemicircle_mem_Icc] at hi

theorem integral_Chebyshev_resolvent_term (r : ℂ) (n : ℕ) :
    (∫ x, 2*(((Chebyshev.T ℝ n).eval x:ℝ):ℂ)*r^n ∂unitSemicircleMeasure) =
      if n = 0 then 2 else if n = 2 then -r^2 else 0 := by
  rw [integral_mul_const,integral_const_mul,integral_complex_ofReal,integral_unitSemicircle_Chebyshev]
  by_cases hn0 : n = 0
  · subst n
    simp
  · rw [ite_eq_right hn0,ite_eq_right hn0]
    by_cases hn2 : n = 2
    · subst n
      norm_num
    · simp [hn2]

theorem integral_unitSemicircle_resolvent_kernel {r : ℂ} (hr : ‖r‖ < 1) :
    (∫ x : ℝ, (1-2*(x:ℂ)*r+r^2)⁻¹ ∂unitSemicircleMeasure) = 1 := by
  have hh := hasSum_integral_of_dominated_convergence
    (μ := unitSemicircleMeasure)
    (F := fun (n : ℕ) (x : ℝ) => 2*(((Chebyshev.T ℝ n).eval x:ℝ):ℂ)*r^n)
    (f := fun x => 1+(1-r^2)/(1-2*(x:ℂ)*r+r^2))
    (fun n _ => 2*‖r‖^n)
    (fun n => (by fun_prop : Measurable (fun x : ℝ => 2*(((Chebyshev.T ℝ n).eval x:ℝ):ℂ)*r^n)).aestronglyMeasurable)
    (fun n => ae_unitSemicircle_mem_Icc.mono (fun x hx => norm_Chebyshev_resolvent_term_le r n hx))
    (ae_of_all _ (fun _ => (summable_geometric_of_lt_one (norm_nonneg r) hr).mul_left 2))
    (integrable_const _)
    (ae_unitSemicircle_mem_Icc.mono (fun x hx => hasSum_Chebyshev_resolvent_kernel hr hx))
  have hTerms : HasSum (fun n : ℕ => if n = 0 then (2:ℂ) else if n = 2 then -r^2 else 0) (2-r^2) := by
    have hs := (hasSum_ite_eq 0 (2:ℂ)).add (hasSum_ite_eq 2 (-r^2))
    convert hs using 1
    funext n
    by_cases h0 : n = 0 <;> by_cases h2 : n = 2 <;> simp_all
  simp_rw [integral_Chebyshev_resolvent_term] at hh
  have hInt := hh.unique hTerms
  have hi := unitSemicircle_inverse_kernel_integrable hr
  have hNonzero : 1-r^2 ≠ 0 := by
    intro hz
    have he : r^2 = 1 := (sub_eq_zero.mp hz).symm
    have hn : ‖r‖^2 = 1 := by simpa only [norm_pow,norm_one] using congrArg norm he
    nlinarith [norm_nonneg r]
  simp only [div_eq_mul_inv] at hInt
  rw [integral_add (integrable_const _) (hi.const_mul (1-r^2)),integral_const,
    probReal_univ,one_smul,integral_const_mul] at hInt
  have hEq : (1-r^2)*(∫ x : ℝ, (1-2*(x:ℂ)*r+r^2)⁻¹ ∂unitSemicircleMeasure) = (1-r^2)*1 := by
    linear_combination hInt
  exact mul_left_cancel₀ hNonzero hEq

end EllipticLaw
