module

public import EllipticLaw.Appendix.SemicircleChebyshevMeasure
public import EllipticLaw.Appendix.CompactMomentConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! # Only the zeroth and second Chebyshev moments survive -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem semicircleScale_quarter : semicircleScale (1 / 4 : ℝ) = 1 := by
  norm_num [semicircleScale, Real.sqrt_div]

theorem unitSemicircleMeasure_eq_quarter : unitSemicircleMeasure = semicircleMeasure (1 / 4 : ℝ) := by
  rw [semicircleMeasure_eq_map_unit, semicircleScale_quarter]
  simp only [one_mul]
  exact Measure.map_id.symm

instance unitSemicircleMeasure_probability : IsProbabilityMeasure unitSemicircleMeasure := by
  rw [unitSemicircleMeasure_eq_quarter]
  infer_instance

theorem ae_unitSemicircle_mem_Icc : ∀ᵐ x ∂unitSemicircleMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [unitSemicircleMeasure_eq_quarter]
  filter_upwards [ae_semicircleMeasure_abs_le (1 / 4 : ℝ)] with x hx
  rw [semicircleScale_quarter] at hx
  exact abs_le.mp hx

theorem integral_unitSemicircle_Chebyshev_difference (n : ℕ) :
    (∫ x, (Chebyshev.T ℝ n).eval x ∂unitSemicircleMeasure) =
      (1 / Real.pi) * ((∫ x, (Chebyshev.T ℝ n).eval x ∂Chebyshev.measureT) -
        ∫ x, (Chebyshev.T ℝ 2).eval x * (Chebyshev.T ℝ n).eval x ∂Chebyshev.measureT) := by
  rw [integral_unitSemicircle_eq_Chebyshev_weight]
  have he : (fun x : ℝ => semicircleChebyshevWeight x * (Chebyshev.T ℝ n).eval x) =
      (fun x => (1 / Real.pi) * ((Chebyshev.T ℝ n).eval x -
        (Chebyshev.T ℝ 2).eval x * (Chebyshev.T ℝ n).eval x)) := by
    funext x
    simp only [semicircleChebyshevWeight, Chebyshev.T_two, eval_sub, eval_mul, eval_ofNat,
      eval_pow, eval_X, eval_one]
    ring
  rw [he, integral_const_mul, integral_sub
    (Chebyshev.integrable_measureT (by fun_prop)) (Chebyshev.integrable_measureT (by fun_prop))]

theorem integral_unitSemicircle_Chebyshev (n : ℕ) :
    (∫ x, (Chebyshev.T ℝ n).eval x ∂unitSemicircleMeasure) =
      if n = 0 then 1 else if n = 2 then -(1 / 2 : ℝ) else 0 := by
  rw [integral_unitSemicircle_Chebyshev_difference]
  by_cases hn0 : n = 0
  · subst n
    rw [ite_eq_left rfl]
    norm_cast
    have h20 : (∫ x, (Chebyshev.T ℝ 2).eval x * (Chebyshev.T ℝ 0).eval x
        ∂Chebyshev.measureT) = 0 := by
      simpa using! Chebyshev.integral_eval_T_real_measureT_of_ne_zero (by norm_num : (2 : ℤ) ≠ 0)
    rw [Chebyshev.integral_eval_T_real_measureT_zero, h20]
    field_simp
    ring
  · rw [ite_eq_right hn0, Chebyshev.integral_eval_T_real_measureT_of_ne_zero (by exact_mod_cast hn0)]
    by_cases hn2 : n = 2
    · subst n
      rw [ite_eq_left rfl]
      have hh := Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero (by norm_num : (2 : ℕ) ≠ 0)
      norm_cast at hh ⊢
      rw [hh]
      field_simp
      ring
    · have hh := Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne (Ne.symm hn2)
      norm_cast at hh
      rw [ite_eq_right hn2, hh]
      simp

theorem abs_Chebyshev_T_le_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    |(Chebyshev.T ℝ n).eval x| ≤ 1 := by
  have hc := Chebyshev.T_real_cos (Real.arccos x) (n : ℤ)
  rw [Real.cos_arccos hx.1 hx.2] at hc
  rw [hc]
  exact Real.abs_cos_le_one _

theorem unitSemicircle_Chebyshev_integrable (n : ℕ) :
    Integrable (fun x => (Chebyshev.T ℝ n).eval x) unitSemicircleMeasure := by
  exact integrable_of_continuousOn_ae_Icc unitSemicircleMeasure ae_unitSemicircle_mem_Icc (by fun_prop)

end EllipticLaw
