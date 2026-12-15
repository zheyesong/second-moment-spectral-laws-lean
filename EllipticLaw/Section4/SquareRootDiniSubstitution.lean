module

public import EllipticLaw.Section4.DiniEnvelope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The square-root substitution for Dini integrals -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem integral_comp_square {δ : ℝ} (hδ : 0 ≤ δ) (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..Real.sqrt δ, g (x ^ 2) * (2 * x)) = ∫ r in (0 : ℝ)..δ, g r := by
  have hderiv (x : ℝ) (_ : x ∈ Set.Ioo (min 0 (Real.sqrt δ)) (max 0 (Real.sqrt δ))) :
      HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1 <;> first | rfl | simp
  have hnonneg (x : ℝ) (hx : x ∈ Set.Ioo (min 0 (Real.sqrt δ)) (max 0 (Real.sqrt δ))) : 0 ≤ 2 * x := by
    rw [min_eq_left (Real.sqrt_nonneg δ), max_eq_right (Real.sqrt_nonneg δ)] at hx
    exact mul_nonneg (by norm_num) hx.1.le
  have hh := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := g) (by fun_prop : ContinuousOn (fun x : ℝ => x ^ 2) (Set.uIcc 0 (Real.sqrt δ))) hderiv hnonneg
  simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), Real.sq_sqrt hδ] using hh

theorem intervalIntegrable_comp_square_iff {δ : ℝ} (hδ : 0 ≤ δ) (g : ℝ → ℝ) :
    IntervalIntegrable (fun x => g (x ^ 2) * (2 * x)) volume 0 (Real.sqrt δ) ↔
      IntervalIntegrable g volume 0 δ := by
  have hderiv (x : ℝ) (_ : x ∈ Set.Ioo (min 0 (Real.sqrt δ)) (max 0 (Real.sqrt δ))) :
      HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1 <;> first | rfl | simp
  have hnonneg (x : ℝ) (hx : x ∈ Set.Ioo (min 0 (Real.sqrt δ)) (max 0 (Real.sqrt δ))) : 0 ≤ 2 * x := by
    rw [min_eq_left (Real.sqrt_nonneg δ), max_eq_right (Real.sqrt_nonneg δ)] at hx
    exact mul_nonneg (by norm_num) hx.1.le
  have hh := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := g) (by fun_prop : ContinuousOn (fun x : ℝ => x ^ 2) (Set.uIcc 0 (Real.sqrt δ))) hderiv hnonneg
  simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), Real.sq_sqrt hδ] using hh

theorem sqrt_dini_pullback_eq (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    f (Real.sqrt (x ^ 2)) / x ^ 2 * (2 * x) = 2 * (f x / x) := by
  rw [Real.sqrt_sq hx]
  by_cases hzero : x = 0
  · simp [hzero]
  · field_simp <;> ring

theorem sqrt_dini_substitution (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ r in (0 : ℝ)..δ, f (Real.sqrt r) / r) = 2 * ∫ x in (0 : ℝ)..Real.sqrt δ, f x / x := by
  rw [← integral_comp_square hδ]
  calc
    _ = ∫ x in (0 : ℝ)..Real.sqrt δ, 2 * (f x / x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (Real.sqrt_nonneg δ)] at hx
      exact sqrt_dini_pullback_eq f hx.1
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem sqrt_dini_intervalIntegrable (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : IntervalIntegrable (fun x => f x / x) volume 0 (Real.sqrt δ)) :
    IntervalIntegrable (fun r => f (Real.sqrt r) / r) volume 0 δ := by
  apply (intervalIntegrable_comp_square_iff hδ _).mp
  apply (hf.const_mul 2).congr
  intro x hx
  have hx0 : 0 ≤ x := by
    rw [Set.uIoc_of_le (Real.sqrt_nonneg δ)] at hx
    exact hx.1.le
  exact (sqrt_dini_pullback_eq f hx0).symm

theorem sqrt_div_intervalIntegrable {δ : ℝ} (hδ : 0 ≤ δ) :
    IntervalIntegrable (fun r => Real.sqrt r / r) volume 0 δ := by
  apply (intervalIntegrable_comp_square_iff hδ _).mp
  apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 (Real.sqrt δ)).congr
  intro x hx
  rw [Set.uIoc_of_le (Real.sqrt_nonneg δ)] at hx
  have hh := sqrt_dini_pullback_eq id hx.1.le
  simp only [id_eq, div_self hx.1.ne', mul_one] at hh
  exact hh.symm

theorem integral_sqrt_div {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ r in (0 : ℝ)..δ, Real.sqrt r / r) = 2 * Real.sqrt δ := by
  have hh := sqrt_dini_substitution id hδ
  simp only [id_eq] at hh
  rw [hh]
  have he : (∫ x in (0 : ℝ)..Real.sqrt δ, x / x) = Real.sqrt δ := by
    calc
      _ = ∫ _x in (0 : ℝ)..Real.sqrt δ, (1 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_nonneg δ)
        intro x hx
        exact div_self hx.1.ne'
      _ = _ := by simp
  rw [he]

end EllipticLaw.Section4
