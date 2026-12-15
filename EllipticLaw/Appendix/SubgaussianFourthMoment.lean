module

public import EllipticLaw.Basic

/-! # A fourth-moment consequence of a sub-Gaussian MGF bound -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem fourth_power_le_exponentials (x : ℝ) :
    x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have hh := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
  norm_num only [Nat.factorial, Nat.cast_ofNat] at hh
  have habs : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
         _ = (x ^ 2) ^ 2 := by rw [sq_abs]
         _ = x ^ 4 := by ring
  rw [habs] at hh
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hh
    nlinarith [Real.exp_nonneg (-x)]
  · rw [abs_of_nonpos hx] at hh
    nlinarith [Real.exp_nonneg x]

theorem subgaussian_fourthMoment_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) :
    (∫ x, X x ^ 4 ∂μ) ≤ 48 * Real.exp (1 / 2) * (c : ℝ) ^ 2 := by
  by_cases hc : c = 0
  · subst c
    have hz := hX.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hi : (∫ x, X x ^ 4 ∂μ) = 0 := integral_eq_zero_of_ae (by
      filter_upwards [hz] with x hx
      simp only [Pi.zero_apply] at hx
      simp [hx])
    simp [hi]
  have hcR : 0 < (c : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hc)
  let r : ℝ := (Real.sqrt (c : ℝ))⁻¹
  have hs : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hcR
  have hr : r ≠ 0 := inv_ne_zero hs.ne'
  have hr2 : r ^ 2 * (c : ℝ) = 1 := by
    dsimp only [r]
    calc (Real.sqrt (c : ℝ))⁻¹ ^ 2 * (c : ℝ) =
        (Real.sqrt (c : ℝ))⁻¹ ^ 2 * (Real.sqrt (c : ℝ)) ^ 2 := by rw [Real.sq_sqrt c.coe_nonneg]
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs.ne']; norm_num
  have hY := hX.const_mul r
  have hint : Integrable (fun x => (r * X x) ^ 4) μ := by
    exact integrable_pow_of_mem_interior_integrableExpSet
      (by simp [hY.integrableExpSet_eq_univ]) 4
  have hright : Integrable (fun x => 24 * (Real.exp (r * X x) + Real.exp (-(r * X x)))) μ := by
    have h1 := hY.integrable_exp_mul 1
    have h2 := hY.integrable_exp_mul (-1)
    simpa only [one_mul, neg_one_mul] using! (h1.add h2).const_mul 24
  have hb := integral_mono hint hright (fun x => fourth_power_le_exponentials (r * X x))
  have h1 := hY.mgf_le 1
  have h2 := hY.mgf_le (-1)
  change mgf (fun x => r * X x) μ 1 ≤ Real.exp ((r ^ 2 * (c : ℝ)) * 1 ^ 2 / 2) at h1
  change mgf (fun x => r * X x) μ (-1) ≤ Real.exp ((r ^ 2 * (c : ℝ)) * (-1) ^ 2 / 2) at h2
  simp only [hr2, one_pow, mul_one, neg_one_sq] at h1 h2
  simp only [integral_const_mul] at hb
  rw [integral_add] at hb
  · have hm1 : (∫ x, Real.exp (r * X x) ∂μ) ≤ Real.exp (1 / 2) := by
      simpa only [mgf, one_mul] using! h1
    have hm2 : (∫ x, Real.exp (-(r * X x)) ∂μ) ≤ Real.exp (1 / 2) := by
      simpa only [mgf, neg_one_mul] using! h2
    have hnorm : (∫ x, (r * X x) ^ 4 ∂μ) = r ^ 4 * ∫ x, X x ^ 4 ∂μ := by
      simp_rw [mul_pow]
      rw [integral_const_mul]
    rw [hnorm] at hb
    have hnormalized : r ^ 4 * (c : ℝ) ^ 2 = 1 := by
      calc r ^ 4 * (c : ℝ) ^ 2 = (r ^ 2 * (c : ℝ)) ^ 2 := by ring
           _ = 1 := by rw [hr2]; norm_num
    have hh : r ^ 4 * (∫ x, X x ^ 4 ∂μ) ≤ 48 * Real.exp (1 / 2) := by linarith
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (c : ℝ))
    calc (∫ x, X x ^ 4 ∂μ) = (r ^ 4 * (c : ℝ) ^ 2) * (∫ x, X x ^ 4 ∂μ) := by rw [hnormalized, one_mul]
      _ = (r ^ 4 * (∫ x, X x ^ 4 ∂μ)) * (c : ℝ) ^ 2 := by ring
      _ ≤ 48 * Real.exp (1 / 2) * (c : ℝ) ^ 2 := hh'
  · simpa only [one_mul] using! hY.integrable_exp_mul 1
  · simpa only [neg_one_mul] using! hY.integrable_exp_mul (-1)

end EllipticLaw
