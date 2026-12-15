module

public import EllipticLaw.Appendix.LocalSubgaussianMGF

/-! # Bernstein tails from a quadratic MGF bound on a finite interval -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem bernstein_upper_tail_of_local_mgf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → ℝ} {v b : ℝ}
    (hv : 0 < v) (hb : 0 < b)
    (hmgf : ∀ t : ℝ, 0 ≤ t → t ≤ b →
      Integrable (fun x => Real.exp (t * Y x)) μ ∧ mgf Y μ t ≤ Real.exp (v * t ^ 2))
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {x | s ≤ Y x} ≤ Real.exp (-min (s ^ 2 / (4 * v)) (b * s / 2)) := by
  have hopt : ∀ t : ℝ, 0 ≤ t → t ≤ b →
      μ.real {x | s ≤ Y x} ≤ Real.exp (-t * s + v * t ^ 2) := by
    intro t ht htb
    have hh := measure_ge_le_exp_mul_mgf (μ := μ) (X := Y) s ht (hmgf t ht htb).1
    apply (hh.trans (mul_le_mul_of_nonneg_left (hmgf t ht htb).2 (Real.exp_nonneg _))).trans_eq
    exact (Real.exp_add _ _).symm
  by_cases hsmall : s / (2 * v) ≤ b
  · have ht : 0 ≤ s / (2 * v) := by positivity
    have hh := hopt (s / (2 * v)) ht hsmall
    have he : -(s / (2 * v)) * s + v * (s / (2 * v)) ^ 2 = -(s ^ 2 / (4 * v)) := by
      field_simp
      ring
    rw [he] at hh
    exact hh.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _)))
  · have hh := hopt b hb.le le_rfl
    have hlarge : 2 * v * b ≤ s := by
      simpa only [mul_comm] using!
        (le_div_iff₀ (show 0 < 2 * v by positivity)).mp (le_of_not_ge hsmall)
    have he : -b * s + v * b ^ 2 ≤ -(b * s / 2) := by nlinarith
    exact hh.trans (Real.exp_le_exp.mpr (he.trans (neg_le_neg (min_le_right _ _))))

theorem bernstein_two_sided_tail_of_local_mgf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → ℝ} {v b : ℝ}
    (hv : 0 < v) (hb : 0 < b)
    (hmgf : ∀ t : ℝ, |t| ≤ b →
      Integrable (fun x => Real.exp (t * Y x)) μ ∧ mgf Y μ t ≤ Real.exp (v * t ^ 2))
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {x | s ≤ |Y x|} ≤ 2 * Real.exp (-min (s ^ 2 / (4 * v)) (b * s / 2)) := by
  have hupper := bernstein_upper_tail_of_local_mgf μ hv hb
    (fun t ht htb => hmgf t (by simpa only [abs_of_nonneg ht] using htb)) hs
  have hlower := bernstein_upper_tail_of_local_mgf (Y := fun x => -Y x) μ hv hb
    (fun t ht htb => by
      have hh := hmgf (-t) (by simpa only [abs_neg, abs_of_nonneg ht] using htb)
      simpa only [mgf, neg_mul, mul_neg, neg_sq] using! hh) hs
  have hset : {x | s ≤ |Y x|} = {x | s ≤ Y x} ∪ {x | s ≤ -Y x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs, le_neg]
  rw [hset]
  exact (measureReal_union_le _ _).trans (by linarith)

end EllipticLaw
