module

public import EllipticLaw.Appendix.SemicircleChebyshevMoments
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The Chebyshev expansion of the real logarithmic kernel -/

@[expose] public section
noncomputable section
open Polynomial

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem Chebyshev_power_pair (x u v : ℂ) (hs : u + v = 2 * x) (hp : u * v = 1) (n : ℕ) :
    u ^ n + v ^ n = 2 * (Chebyshev.T ℂ n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simpa using hs
  | more n ih0 ih1 =>
    have hrec : (Chebyshev.T ℂ ((n + 2 : ℕ) : ℤ)).eval x =
        2 * x * (Chebyshev.T ℂ ((n + 1 : ℕ) : ℤ)).eval x - (Chebyshev.T ℂ (n : ℤ)).eval x := by
      push_cast
      rw [Chebyshev.T_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [hrec]
    calc
      _ = (u + v) * (u ^ (n + 1) + v ^ (n + 1)) -
          (u * v) * (u ^ n + v ^ n) := by simp only [pow_succ]; ring
      _ = _ := by rw [hs, hp, ih0, ih1]; ring

theorem exists_unit_power_pair {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u + v = 2 * (x : ℂ) ∧ u * v = 1 := by
  let u : ℂ := ⟨x, Real.sqrt (1 - x ^ 2)⟩
  let v : ℂ := ⟨x, -Real.sqrt (1 - x ^ 2)⟩
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hu : Complex.normSq u = 1 := by
    change x * x + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1
    nlinarith [Real.sq_sqrt hx2]
  have hv : Complex.normSq v = 1 := by
    change x * x + (-Real.sqrt (1 - x ^ 2)) * (-Real.sqrt (1 - x ^ 2)) = 1
    nlinarith [Real.sq_sqrt hx2]
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · nlinarith [Complex.normSq_eq_norm_sq u, norm_nonneg u]
  · nlinarith [Complex.normSq_eq_norm_sq v, norm_nonneg v]
  · apply Complex.ext <;> simp [u, v, Complex.mul_re, Complex.mul_im]
    ring
  · apply Complex.ext <;> simp [u, v, Complex.mul_re, Complex.mul_im]
    · nlinarith [Real.sq_sqrt hx2]
    · ring

theorem Chebyshev_log_kernel_ne_zero {r : ℂ} (hr : ‖r‖ < 1) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 1 - 2 * (x : ℂ) * r + r ^ 2 ≠ 0 := by
  obtain ⟨u, v, hu, hv, hs, hp⟩ := exists_unit_power_pair hx
  have hf (w : ℂ) (hw : ‖w‖ = 1) : 1 - r * w ≠ 0 := by
    intro he
    have he' : r * w = 1 := (sub_eq_zero.mp he).symm
    have hn : ‖r * w‖ = 1 := by rw [he', norm_one]
    rw [norm_mul, hw, mul_one] at hn
    linarith
  have he : (1 - r * u) * (1 - r * v) = 1 - 2 * (x : ℂ) * r + r ^ 2 := by
    calc
      _ = 1 - (u + v) * r + (u * v) * r ^ 2 := by ring
      _ = _ := by rw [hs, hp, one_mul]
  rw [← he]
  exact mul_ne_zero (hf u hu) (hf v hv)

theorem hasSum_Chebyshev_log_kernel {r : ℂ} (hr : ‖r‖ < 1) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ => -2 * (r ^ n / (n : ℂ)).re * (Chebyshev.T ℝ n).eval x)
      (Real.log ‖1 - 2 * (x : ℂ) * r + r ^ 2‖) := by
  obtain ⟨u, v, hu, hv, hs, hp⟩ := exists_unit_power_pair hx
  have hru : ‖r * u‖ < 1 := by simpa only [norm_mul, hu, mul_one] using hr
  have hrv : ‖r * v‖ < 1 := by simpa only [norm_mul, hv, mul_one] using hr
  have hnu : 1 - r * u ≠ 0 := by
    intro he
    have he' : r * u = 1 := (sub_eq_zero.mp he).symm
    rw [he', norm_one] at hru
    exact (lt_irrefl _ hru)
  have hnv : 1 - r * v ≠ 0 := by
    intro he
    have he' : r * v = 1 := (sub_eq_zero.mp he).symm
    rw [he', norm_one] at hrv
    exact (lt_irrefl _ hrv)
  have hfac : (1 - r * u) * (1 - r * v) = 1 - 2 * (x : ℂ) * r + r ^ 2 := by
    calc
      _ = 1 - (u + v) * r + (u * v) * r ^ 2 := by ring
      _ = _ := by rw [hs, hp, one_mul]
  have hh := ((Complex.hasSum_taylorSeries_neg_log hru).add
    (Complex.hasSum_taylorSeries_neg_log hrv)).neg
  have hreal := Complex.reCLM.hasSum hh
  simp only [Complex.reCLM_apply] at hreal
  have htarget : (-(-(Complex.log (1 - r * u)) + -(Complex.log (1 - r * v)))).re =
      Real.log ‖1 - 2 * (x : ℂ) * r + r ^ 2‖ := by
    simp only [Complex.neg_re, Complex.add_re, Complex.log_re]
    simp only [neg_add, neg_neg]
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hnu) (norm_ne_zero_iff.mpr hnv), ← norm_mul, hfac]
  rw [htarget] at hreal
  convert hreal using 1
  funext n
  have he := Chebyshev_power_pair (x : ℂ) u v hs hp n
  have he' : u ^ n + v ^ n = 2 * (((Chebyshev.T ℝ n).eval x : ℝ) : ℂ) := by
    rw [Chebyshev.complex_ofReal_eval_T]
    exact he
  have ht : (r * u) ^ n / (n : ℂ) + (r * v) ^ n / (n : ℂ) =
      (r ^ n / (n : ℂ)) * (2 * (((Chebyshev.T ℝ n).eval x : ℝ) : ℂ)) := by
    rw [mul_pow, mul_pow, ← add_div, ← mul_add, he']
    ring
  rw [ht]
  simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  norm_num
  ring

end EllipticLaw
