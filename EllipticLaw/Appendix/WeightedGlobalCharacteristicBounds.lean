module

public import EllipticLaw.Appendix.WeightedCharacteristicBounds

/-! # Gaussian bounds with an exponentially small plateau for independent sums -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem weighted_min_square_lower {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∑ i, (w i) ^ 2 = 1) {b : ℝ} (hb : 0 < b)
    (hwb : ∀ i, |w i| ≤ b) (t : ℝ) :
    min (t ^ 2) (b⁻¹ ^ 2) ≤ ∑ i, min ((w i * t) ^ 2) 1 := by
  have hterm : ∀ i, w i ^ 2 * min (t ^ 2) (b⁻¹ ^ 2) ≤ min ((w i * t) ^ 2) 1 := by
    intro i
    apply le_min
    · have hh := mul_le_mul_of_nonneg_left (min_le_left (t ^ 2) (b⁻¹ ^ 2)) (sq_nonneg (w i))
      nlinarith
    · have hw2 : w i ^ 2 ≤ b ^ 2 := by
        nlinarith [hwb i, abs_nonneg (w i), sq_abs (w i)]
      calc
        _ ≤ b ^ 2 * b⁻¹ ^ 2 := mul_le_mul hw2 (min_le_right (t ^ 2) (b⁻¹ ^ 2))
          (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg b)
        _ = 1 := by field_simp
  calc
    _ = ∑ i, w i ^ 2 * min (t ^ 2) (b⁻¹ ^ 2) := by rw [← Finset.sum_mul, hw, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hterm i)

theorem independent_weighted_global_char_bound {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (w : ι → ℝ)
    (hw : ∑ i, (w i) ^ 2 = 1) {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b)
    (hgap : ∀ i t, ‖charFun (μ.map (X i)) t‖ ≤ Real.exp (-c * min (t ^ 2) 1))
    (hwb : ∀ i, |w i| ≤ b) (t : ℝ) :
    ‖charFun (μ.map (fun ω => ∑ i, w i * X i ω)) t‖ ≤
      Real.exp (-c * t ^ 2) + Real.exp (-c * b⁻¹ ^ 2) := by
  rw [independent_weighted_charFun μ X hX hi w t, norm_prod]
  calc
    _ ≤ ∏ i, Real.exp (-c * min ((w i * t) ^ 2) 1) := by
      apply Finset.prod_le_prod₀
      · intro i _; positivity
      · intro i _; exact hgap i (w i * t)
    _ = Real.exp (-c * ∑ i, min ((w i * t) ^ 2) 1) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ Real.exp (-c * min (t ^ 2) (b⁻¹ ^ 2)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (weighted_min_square_lower w hw hb hwb t) (by linarith)
    _ ≤ _ := by
      rcases le_total (t ^ 2) (b⁻¹ ^ 2) with ht | ht
      · rw [min_eq_left ht]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [min_eq_right ht]
        exact le_add_of_nonneg_left (Real.exp_pos _).le

end EllipticLaw
