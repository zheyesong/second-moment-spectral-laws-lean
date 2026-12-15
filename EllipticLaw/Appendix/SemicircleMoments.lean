module

public import EllipticLaw.Appendix.SemicircleMeasure

/-! # Catalan moments of the explicit semicircle comparison measure -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem semicircle_neg_even_power (x : ℝ) (n : ℕ) : (-x) ^ (2 * n) = x ^ (2 * n) := by
  rw [pow_mul, neg_sq, ← pow_mul]

theorem semicircle_neg_odd_power (x : ℝ) (n : ℕ) : (-x) ^ (2 * n + 1) = -(x ^ (2 * n + 1)) := by
  rw [pow_succ, pow_succ, semicircle_neg_even_power]
  ring

theorem semicircle_signed_sqrt_even_power {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (n : ℕ) :
    (semicircleScale b * Real.sqrt x) ^ (2 * n) = (4 * b) ^ n * x ^ n := by
  rw [pow_mul, mul_pow, semicircleScale_sq hb, Real.sq_sqrt hx, mul_pow]

theorem semicircleMeasure_even_moment {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) ∂semicircleMeasure b) = catalanMoment b n := by
  rw [integral_semicircleMeasure b (fun x : ℝ => x ^ (2 * n)) (by fun_prop)
    (semicircleMeasure_power_integrable b (2 * n))]
  have hneg : (∫ x, (-(semicircleScale b * Real.sqrt x)) ^ (2 * n) ∂semicircleSquareLaw) =
      ∫ x, (semicircleScale b * Real.sqrt x) ^ (2 * n) ∂semicircleSquareLaw := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => semicircle_neg_even_power _ _)
  rw [hneg]
  have hp : (∫ x, (semicircleScale b * Real.sqrt x) ^ (2 * n) ∂semicircleSquareLaw) =
      (4 * b) ^ n * ((catalan n : ℝ) / (4 : ℝ) ^ n) := by
    calc
      _ = ∫ x, (4 * b) ^ n * x ^ n ∂semicircleSquareLaw := by
        apply integral_congr_ae
        filter_upwards [ae_semicircleSquareLaw_mem_Ioo] with x hx
        exact semicircle_signed_sqrt_even_power hb hx.1.le n
      _ = _ := by rw [integral_const_mul, semicircleSquareLaw_moment]
  rw [hp]
  unfold catalanMoment
  rw [mul_pow]
  field_simp
  ring

theorem semicircleMeasure_odd_moment (b : ℝ) (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n + 1) ∂semicircleMeasure b) = 0 := by
  rw [integral_semicircleMeasure b (fun x : ℝ => x ^ (2 * n + 1)) (by fun_prop)
    (semicircleMeasure_power_integrable b (2 * n + 1))]
  have hneg : (∫ x, (-(semicircleScale b * Real.sqrt x)) ^ (2 * n + 1) ∂semicircleSquareLaw) =
      -(∫ x, (semicircleScale b * Real.sqrt x) ^ (2 * n + 1) ∂semicircleSquareLaw) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => semicircle_neg_odd_power _ _)
  rw [hneg]
  ring

end EllipticLaw
