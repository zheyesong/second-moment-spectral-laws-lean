module

public import EllipticLaw.Appendix.MixtureError

/-! # Appendix A.5: mean-square convergence controls the second moments -/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

variable {Ω : Type*} [MeasurableSpace Ω]

set_option backward.isDefEq.respectTransparency false

theorem norm_square_difference_bound (a b : ℂ) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * ‖a‖ * ‖a - b‖ + ‖a - b‖ ^ 2 := by
  have hdiff := abs_norm_sub_norm_le a b
  have hb : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
    have h := norm_sub_le a (a - b)
    simpa only [sub_sub_cancel] using h
  have he : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
  rw [he, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h := mul_le_mul_of_nonneg_right hdiff (add_nonneg (norm_nonneg a) (norm_nonneg b))
  nlinarith [norm_nonneg (a - b)]

theorem integral_norm_mul_le_sqrt (μ : Measure Ω) {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, one_div, Real.sqrt_eq_rpow] using h

theorem second_moment_difference_bound (μ : Measure Ω) {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |(∫ x, ‖f x‖ ^ 2 ∂μ) - ∫ x, ‖g x‖ ^ 2 ∂μ| ≤
      2 * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) +
        ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  have hi := memLp_norm_square_integrable hf
  have hj := memLp_norm_square_integrable hg
  have hd : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := by
    simpa only [Pi.sub_apply] using memLp_norm_square_integrable (hf.sub hg)
  have hc : Integrable (fun x => ‖f x‖ * ‖f x - g x‖) μ := by
    have h := hf.norm.integrable_mul (hf.sub hg).norm
    have he : ((fun x => ‖f x‖) * (fun x => ‖(f - g) x‖)) =
        (fun x => ‖f x‖ * ‖f x - g x‖) := by funext x; rfl
    rw [he] at h
    exact h
  rw [← integral_sub hi hj]
  calc
    |∫ x, ‖f x‖ ^ 2 - ‖g x‖ ^ 2 ∂μ| ≤ ∫ x, |‖f x‖ ^ 2 - ‖g x‖ ^ 2| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, 2 * (‖f x‖ * ‖f x - g x‖) + ‖f x - g x‖ ^ 2 ∂μ := by
      apply integral_mono (hi.sub hj).abs ((hc.const_mul 2).add hd)
      intro x
      simpa only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, mul_assoc] using norm_square_difference_bound (f x) (g x)
    _ = 2 * (∫ x, ‖f x‖ * ‖f x - g x‖ ∂μ) + ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
      rw [integral_add (hc.const_mul 2) hd, integral_const_mul]
    _ ≤ _ := by
      have h := integral_norm_mul_le_sqrt μ hf (hf.sub hg)
      simp only [Pi.sub_apply] at h
      nlinarith

theorem second_moment_tendsto_of_mean_square
    (μ : ℕ → Measure Ω) (f g : ℕ → Ω → ℂ)
    (hf : ∀ᶠ m in atTop, MemLp (f m) 2 (μ m))
    (hg : ∀ᶠ m in atTop, MemLp (g m) 2 (μ m))
    {A : ℝ} (hA : Tendsto (fun m => ∫ x, ‖f m x‖ ^ 2 ∂μ m) atTop (nhds A))
    (he : Tendsto (fun m => ∫ x, ‖f m x - g m x‖ ^ 2 ∂μ m) atTop (nhds 0)) :
    Tendsto (fun m => ∫ x, ‖g m x‖ ^ 2 ∂μ m) atTop (nhds A) := by
  have hd : Tendsto (fun m => |(∫ x, ‖f m x‖ ^ 2 ∂μ m) - ∫ x, ‖g m x‖ ^ 2 ∂μ m|)
      atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
      (by
        filter_upwards [hf, hg] with m hfm hgm
        exact second_moment_difference_bound (μ m) hfm hgm)
    have h := ((hA.sqrt.mul he.sqrt).const_mul 2).add he
    simpa only [Real.sqrt_zero, mul_zero, add_zero, mul_assoc] using h
  have hsub : Tendsto (fun m => (∫ x, ‖f m x‖ ^ 2 ∂μ m) - ∫ x, ‖g m x‖ ^ 2 ∂μ m)
      atTop (nhds 0) := (tendsto_zero_iff_abs_tendsto_zero _).mpr hd
  have h := hA.sub hsub
  simpa only [sub_sub_cancel, sub_zero] using h

end EllipticLaw
