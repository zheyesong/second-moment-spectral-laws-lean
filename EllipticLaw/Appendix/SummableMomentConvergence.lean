module

public import EllipticLaw.Basic

/-! # Almost-sure convergence from summable moments

No independence between dimensions is required. The proof uses Tonelli through
the summability theorem for L1 norms; it is the summable-moment form of the
Markov--Borel--Cantelli argument used after Lemma 2.10.
-/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ae_tendsto_zero_of_summable_integral_norm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {E : Type*} [NormedAddCommGroup E] (f : ℕ → Ω → E)
    (hi : ∀ n, Integrable (f n) μ)
    (hs : Summable (fun n => ∫ x, ‖f n x‖ ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (nhds 0) := by
  have he (n : ℕ) : eLpNorm (f n) 1 μ = ENNReal.ofReal (∫ x, ‖f n x‖ ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_enorm (hi n)]
  have hsum : (∑' n, eLpNorm (f n) 1 μ) ≠ ∞ := by
    simp_rw [he]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl hsum] with x hx
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hx.tendsto_atTop_zero

theorem ae_tendsto_zero_of_summable_fourth_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (fun x => f n x ^ 4) μ)
    (hs : Summable (fun n => ∫ x, f n x ^ 4 ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (nhds 0) := by
  have hsn : Summable (fun n => ∫ x, ‖f n x ^ 4‖ ∂μ) := by
    have he4 (a : ℝ) : ‖a ^ 4‖ = a ^ 4 := Real.norm_of_nonneg (by positivity)
    simp_rw [he4]
    exact hs
  filter_upwards [ae_tendsto_zero_of_summable_integral_norm μ (fun n x => f n x ^ 4) hi hsn]
    with x hx
  have hh := hx.sqrt.sqrt
  have he (n : ℕ) : Real.sqrt (Real.sqrt (f n x ^ 4)) = |f n x| := by
    rw [show f n x ^ 4 = (f n x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_sq_eq_abs]
  simp_rw [he, Real.sqrt_zero] at hh
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hh

theorem ae_tendsto_zero_of_fourth_moment_rate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℝ) (C : ℝ)
    (hi : ∀ n, Integrable (fun x => f n x ^ 4) μ)
    (hb : ∀ n, (∫ x, f n x ^ 4 ∂μ) ≤ C / (n + 1 : ℝ) ^ 2) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (nhds 0) := by
  apply ae_tendsto_zero_of_summable_fourth_moments μ f hi
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => by positivity)) hb
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hh := ((summable_nat_add_iff 1).mpr hs).mul_left C
  simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using! hh

theorem ae_normalized_fluctuation_zero_of_fourth_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : ℕ → Ω → ℝ) (C : ℝ)
    (hi : ∀ n, Integrable (fun x => (F n x - ∫ y, F n y ∂μ) ^ 4) μ)
    (hb : ∀ n, (∫ x, (F n x - ∫ y, F n y ∂μ) ^ 4 ∂μ) ≤ C * (n + 1 : ℝ) ^ 2) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (F n x - ∫ y, F n y ∂μ) / (n + 1 : ℝ))
      atTop (nhds 0) := by
  apply ae_tendsto_zero_of_fourth_moment_rate μ _ C
  · intro n
    simpa only [div_pow] using! (hi n).div_const ((n + 1 : ℝ) ^ 4)
  · intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    simp_rw [div_pow]
    rw [integral_div]
    calc
      _ ≤ (C * (n + 1 : ℝ) ^ 2) / (n + 1 : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right (hb n) (by positivity)
      _ = C / (n + 1 : ℝ) ^ 2 := by field_simp

end EllipticLaw
