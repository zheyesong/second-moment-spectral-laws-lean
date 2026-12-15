module

public import EllipticLaw.Appendix.ChebyshevLogSeries
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # A geometric Chebyshev expansion of the semicircle resolvent kernel -/

@[expose] public section
noncomputable section
open Polynomial

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem hasSum_Chebyshev_resolvent_kernel {r : ℂ} (hr : ‖r‖ < 1) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ => 2*(((Chebyshev.T ℝ n).eval x:ℝ):ℂ)*r^n)
      (1+(1-r^2)/(1-2*(x:ℂ)*r+r^2)) := by
  obtain ⟨u,v,hu,hv,hs,hp⟩ := exists_unit_power_pair hx
  have hru : ‖r*u‖ < 1 := by simpa only [norm_mul,hu,mul_one] using hr
  have hrv : ‖r*v‖ < 1 := by simpa only [norm_mul,hv,mul_one] using hr
  have hnu : 1-r*u ≠ 0 := by
    intro hz
    have he : r*u = 1 := (sub_eq_zero.mp hz).symm
    rw [he,norm_one] at hru
    exact (lt_irrefl _ hru)
  have hnv : 1-r*v ≠ 0 := by
    intro hz
    have he : r*v = 1 := (sub_eq_zero.mp hz).symm
    rw [he,norm_one] at hrv
    exact (lt_irrefl _ hrv)
  have hfac : (1-r*u)*(1-r*v) = 1-2*(x:ℂ)*r+r^2 := by
    calc
      _ = 1-(u+v)*r+(u*v)*r^2 := by ring
      _ = _ := by rw [hs,hp,one_mul]
  have hk := Chebyshev_log_kernel_ne_zero hr hx
  have hVal : (1-r*u)⁻¹+(1-r*v)⁻¹ = 1+(1-r^2)/(1-2*(x:ℂ)*r+r^2) := by
    calc
      _ = (2-r*(u+v))/((1-r*u)*(1-r*v)) := by field_simp; ring
      _ = (2-2*(x:ℂ)*r)/(1-2*(x:ℂ)*r+r^2) := by rw [hs,hfac]; ring
      _ = _ := by field_simp; ring
  have hh := (hasSum_geometric_of_norm_lt_one hru).add (hasSum_geometric_of_norm_lt_one hrv)
  rw [hVal] at hh
  convert hh using 1
  funext n
  have he := Chebyshev_power_pair (x:ℂ) u v hs hp n
  have he' : u^n+v^n = 2*(((Chebyshev.T ℝ n).eval x:ℝ):ℂ) := by
    rw [Chebyshev.complex_ofReal_eval_T]
    exact he
  rw [mul_pow,mul_pow,← mul_add,he']
  ring

theorem norm_Chebyshev_resolvent_term_le (r : ℂ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖2*(((Chebyshev.T ℝ n).eval x:ℝ):ℂ)*r^n‖ ≤ 2*‖r‖^n := by
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  rw [show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_right (by nlinarith [abs_Chebyshev_T_le_one hx n]) (pow_nonneg (norm_nonneg r) n)

end EllipticLaw
