module

public import EllipticLaw.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Distance to the focal segment from denominator coordinate bounds -/

@[expose] public section
noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem complex_dist_real_sq (z : ℂ) (a : ℝ) :
    dist z (a : ℂ) ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

theorem focalSegment_closed (ρ : ℝ) : IsClosed (focalSegment ρ) := by
  have h1 : IsClosed {z : ℂ | z.im = 0} := isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {z : ℂ | -(2 * Real.sqrt ρ) ≤ z.re} := isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {z : ℂ | z.re ≤ 2 * Real.sqrt ρ} := isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

theorem focalSegment_nonempty (ρ : ℝ) : (focalSegment ρ).Nonempty := by
  refine ⟨0, ?_⟩
  change (0 : ℝ) = 0 ∧ -(2 * Real.sqrt ρ) ≤ 0 ∧ 0 ≤ 2 * Real.sqrt ρ
  exact ⟨rfl, by linarith [Real.sqrt_nonneg ρ], by positivity⟩

theorem focalSegment_infDist_pos {ρ : ℝ} {z : ℂ} (hz : z ∉ focalSegment ρ) :
    0 < Metric.infDist z (focalSegment ρ) :=
  ((focalSegment_closed ρ).notMem_iff_infDist_pos (focalSegment_nonempty ρ)).mp hz

theorem infDist_focalSegment_le_norm {ρ : ℝ} (z D : ℂ)
    (hIm : |z.im| ≤ |D.im|)
    (hRe : 2 * Real.sqrt ρ < |z.re| → |z.re - D.re| ≤ Real.sqrt ρ) :
    Metric.infDist z (focalSegment ρ) ≤ ‖D‖ := by
  have hr := Real.sqrt_nonneg ρ
  by_cases hinside : |z.re| ≤ 2 * Real.sqrt ρ
  · have hw : (z.re : ℂ) ∈ focalSegment ρ := by
      change (0 : ℝ) = 0 ∧ -(2 * Real.sqrt ρ) ≤ z.re ∧ z.re ≤ 2 * Real.sqrt ρ
      exact ⟨rfl, abs_le.mp hinside⟩
    calc
      _ ≤ dist z (z.re : ℂ) := Metric.infDist_le_dist_of_mem hw
      _ = |z.im| := by
        rw [Complex.dist_of_re_eq (by simp), Complex.ofReal_im, Real.dist_eq, sub_zero]
      _ ≤ |D.im| := hIm
      _ ≤ ‖D‖ := Complex.abs_im_le_norm D
  · have hout : 2 * Real.sqrt ρ < |z.re| := lt_of_not_ge hinside
    have hdiff := hRe hout
    have htri := abs_add_le (z.re - D.re) D.re
    rw [sub_add_cancel] at htri
    have hbound : |z.re| - 2 * Real.sqrt ρ ≤ |D.re| := by linarith
    have hReSq : (|z.re| - 2 * Real.sqrt ρ) ^ 2 ≤ D.re ^ 2 := by
      have hh := pow_le_pow_left₀ (by linarith : 0 ≤ |z.re| - 2 * Real.sqrt ρ) hbound 2
      simpa only [sq_abs] using hh
    have hImSq : z.im ^ 2 ≤ D.im ^ 2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg z.im) hIm 2
      simpa only [sq_abs] using hh
    obtain ⟨a, ha, hsq⟩ : ∃ a : ℝ,
        -(2 * Real.sqrt ρ) ≤ a ∧ a ≤ 2 * Real.sqrt ρ ∧
        (z.re - a) ^ 2 = (|z.re| - 2 * Real.sqrt ρ) ^ 2 := by
      by_cases hz : 0 ≤ z.re
      · refine ⟨2 * Real.sqrt ρ, by linarith, le_rfl, ?_⟩
        rw [abs_of_nonneg hz]
      · refine ⟨-(2 * Real.sqrt ρ), le_rfl, by linarith, ?_⟩
        rw [abs_of_neg (lt_of_not_ge hz)]
        ring
    have hw : (a : ℂ) ∈ focalSegment ρ := by
      exact ⟨by simp, ha, hsq.1⟩
    have hd : dist z (a : ℂ) ≤ ‖D‖ := by
      have he := complex_dist_real_sq z a
      rw [hsq.2] at he
      have hn := Complex.sq_norm D
      simp only [Complex.normSq_apply] at hn
      nlinarith [dist_nonneg (x := z) (y := (a : ℂ)), norm_nonneg D]
    exact (Metric.infDist_le_dist_of_mem hw).trans hd

end EllipticLaw
