module

public import EllipticLaw.Appendix.RedrawError

/-! # Appendix A.5: redraw coupling converges for every square-integrable observable -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

variable {Ω : Type*} [MeasurableSpace Ω]

theorem exhaustion_probability_tendsto_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hcover : (⋃ n, E n) = Set.univ) :
    Tendsto (fun n => μ.real (E n)) atTop (nhds 1) := by
  have hi : IntegrableOn (fun _ : Ω => (1 : ℝ)) (⋃ n, E n) μ := (integrable_const _).restrict
  have h := tendsto_setIntegral_of_monotone hE hmono hi
  simpa [hcover] using h

theorem exhaustion_tail_integral_tendsto_zero (μ : Measure Ω) (E : ℕ → Set Ω)
    (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E) (hcover : (⋃ n, E n) = Set.univ)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x in (E n)ᶜ, f x ∂μ) atTop (nhds 0) := by
  have h := tendsto_setIntegral_of_monotone hE hmono (show IntegrableOn f (⋃ n, E n) μ from hf.restrict)
  rw [hcover, setIntegral_univ] at h
  have hdiff := (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => ∫ x, f x ∂μ) atTop (nhds (∫ x, f x ∂μ))).sub h
  simp only [sub_self] at hdiff
  exact hdiff.congr' (Filter.Eventually.of_forall (fun n => (setIntegral_compl (hE n) hf).symm))

theorem conditional_square_moment_le_twice (μ : Measure Ω) (E : Set Ω)
    (hhalf : (1 : ℝ) / 2 ≤ μ.real E) {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂cond μ E) ≤ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hq : 0 < μ.real E := by linarith
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hset := setIntegral_le_integral (s := E) hsq (Filter.Eventually.of_forall (fun _ => sq_nonneg ‖f _‖))
  have hM : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  calc
    _ = (∫ x in E, ‖f x‖ ^ 2 ∂μ) / μ.real E := by rw [integral_cond]; ring
    _ ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) / μ.real E := div_le_div_of_nonneg_right hset hq.le
    _ ≤ _ := (div_le_iff₀ hq).mpr (by nlinarith)

/-- The same coupling converges in mean square for `U`, `V`, and the product `UV`.
Only square-integrability of the chosen observable is used. -/
theorem redraw_mean_square_tendsto_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hcover : (⋃ n, E n) = Set.univ) {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    Tendsto (fun n => ∫ ω : Ω × Ω, ‖f ω.1 - f (redrawState (E n) ω)‖ ^ 2
      ∂redrawCoupling μ (E n)) atTop (nhds 0) := by
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hprob := exhaustion_probability_tendsto_one μ E hE hmono hcover
  have htail := exhaustion_tail_integral_tendsto_zero μ E hE hmono hcover hsq
  have hcompl : Tendsto (fun n => μ.real (E n)ᶜ) atTop (nhds 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub hprob
    simp only [sub_self] at h
    exact h.congr' (Filter.Eventually.of_forall (fun n => (probReal_compl_eq_one_sub (hE n)).symm))
  have hhalf : ∀ᶠ n in atTop, (1 : ℝ) / 2 ≤ μ.real (E n) :=
    ((tendsto_order.mp hprob).1 _ (by norm_num)).mono (fun _ h => h.le)
  have hlim : Tendsto (fun n =>
      2 * (∫ x in (E n)ᶜ, ‖f x‖ ^ 2 ∂μ) + 4 * μ.real (E n)ᶜ * (∫ x, ‖f x‖ ^ 2 ∂μ))
      atTop (nhds 0) := by
    simpa only [mul_zero, zero_mul, zero_add] using
      (htail.const_mul 2).add ((hcompl.const_mul 4).mul_const (∫ x, ‖f x‖ ^ 2 ∂μ))
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => integral_nonneg (fun _ => sq_nonneg _))) _ hlim
  filter_upwards [hhalf] with n hn
  have hpos : μ (E n) ≠ 0 := by
    intro hz
    have hzero : μ.real (E n) = 0 := by simp [Measure.real, hz]
    linarith
  have hbound := redraw_mean_square_bound μ (E n) (hE n) hpos hf
  have hmom := conditional_square_moment_le_twice μ (E n) hn hf
  have hcoeff : (0 : ℝ) ≤ 2 * μ.real (E n)ᶜ := mul_nonneg (by norm_num) measureReal_nonneg
  have hm := mul_le_mul_of_nonneg_left hmom hcoeff
  nlinarith

end EllipticLaw
