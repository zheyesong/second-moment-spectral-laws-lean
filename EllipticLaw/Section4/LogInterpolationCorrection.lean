module

public import EllipticLaw.Section4.BinaryStrongConcavity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The square-root correction for a logarithmic interpolation integral -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem neg_two_mul_log_le_one_sub_sq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    -2 * u * Real.log u ≤ 1 - u ^ 2 := by
  let F : ℝ → ℝ := fun x => 1 - x ^ 2 + 2 * (x * Real.log x)
  have hc : ContinuousOn F (Icc (0 : ℝ) 1) :=
    ((continuous_const.sub (continuous_id.pow 2)).add (Real.continuous_mul_log.const_mul 2)).continuousOn
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt F (2 * (Real.log x + 1 - x)) x := by
    have hh := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).add
      ((Real.hasDerivAt_mul_log hx.ne').const_mul 2)
    convert hh using 1
    · rfl
    · dsimp
      ring
  have ha : AntitoneOn F (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => 2 * (Real.log x + 1 - x))
      (convex_Icc 0 1) hc ?_ ?_
    · intro x hx
      simp only [interior_Icc, mem_Ioo] at hx
      exact (hd x hx.1).hasDerivWithinAt
    · intro x hx
      simp only [interior_Icc, mem_Ioo] at hx
      linarith [Real.log_le_sub_one_of_pos hx.1]
  have hh := ha hu (by simp : (1 : ℝ) ∈ Icc 0 1) hu.2
  dsimp only [F] at hh
  simp only [one_pow, sub_self, Real.log_one, mul_zero, zero_add] at hh
  nlinarith

theorem log_interpolation_correction_bound {h : ℝ} (hh : 0 ≤ h) (hh1 : h < 1) :
    -(h * Real.log h) / (1 - h) ≤ Real.sqrt h := by
  let u := Real.sqrt h
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh1.le⟩
  have hs : u ^ 2 = h := Real.sq_sqrt hh
  have hl : Real.log h = 2 * Real.log u := by
    dsimp only [u]
    rw [Real.log_sqrt hh]
    ring
  have hbound := mul_le_mul_of_nonneg_left (neg_two_mul_log_le_one_sub_sq hu) hu.1
  change -(h * Real.log h) / (1 - h) ≤ u
  rw [hl, ← hs]
  apply (div_le_iff₀ (by nlinarith : 0 < 1 - u ^ 2)).mpr
  nlinarith

theorem integral_log_interpolation_formula {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (∫ t in (0 : ℝ)..1, Real.log ((1 - t) * b + t * a)) =
      Real.log b - 1 - (a / b) * Real.log (a / b) / (1 - a / b) := by
  have he : (fun t : ℝ => Real.log ((1 - t) * b + t * a)) =
      (fun t => Real.log ((a - b) * t + b)) := by
    funext t
    congr 1
    ring
  rw [he, intervalIntegral.integral_comp_mul_add Real.log (sub_ne_zero.mpr hab) b]
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
  rw [integral_log, Real.log_div ha.ne' hb.ne']
  have hd : 1 - a / b ≠ 0 := by
    intro hh
    have he' : a / b = 1 := by linarith
    exact hab ((div_eq_one_iff_eq hb.ne').mp he')
  field_simp [hb.ne', sub_ne_zero.mpr hab, hd]
  <;> ring

theorem integral_log_interpolation_upper {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in (0 : ℝ)..1, Real.log ((1 - t) * b + t * a)) ≤ Real.log b - 1 + Real.sqrt (a / b) := by
  have hb : 0 < b := ha.trans_le hab
  by_cases he : a = b
  · subst a
    have hf : (fun t : ℝ => Real.log ((1 - t) * b + t * b)) = (fun _ => Real.log b) := by
      funext t
      congr 1
      ring
    rw [hf, intervalIntegral.integral_const, div_self hb.ne', Real.sqrt_one]
    simp only [sub_zero, one_smul]
    linarith
  · rw [integral_log_interpolation_formula ha hb he]
    have hcorr := log_interpolation_correction_bound (div_nonneg ha.le hb.le)
      ((div_lt_one hb).mpr (lt_of_le_of_ne hab he))
    rw [neg_div] at hcorr
    linarith

end EllipticLaw.Section4
