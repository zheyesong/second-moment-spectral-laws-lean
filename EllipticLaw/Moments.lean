module

public import EllipticLaw.Basic

/-! # The second/fourth moment inequality used in Proposition 3.2 -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

/-- The probability-space Cauchy--Schwarz inequality, proved by integrating a
centered square. No positivity assumption on `f` is needed. -/
theorem integral_sq_le_integral_square {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let m := ∫ ω, f ω ∂μ
  have hn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have heq : (∫ ω, (f ω - m) ^ 2 ∂μ) = (∫ ω, f ω ^ 2 ∂μ) - m ^ 2 := by
    calc
      (∫ ω, (f ω - m) ^ 2 ∂μ) = ∫ ω, f ω ^ 2 - (2 * m) * f ω + m ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall (fun _ => by ring))
      _ = _ := by
        have hlin : Integrable (fun ω => (2 * m) * f ω) μ := hf.const_mul (2 * m)
        have hc : Integrable (fun _ : Ω => m ^ 2) μ := integrable_const (m ^ 2)
        have hadd := integral_add (hf2.sub hlin) hc
        have hsub := integral_sub hf2 hlin
        simp only [Pi.sub_apply] at hadd hsub
        rw [hadd, hsub, integral_const_mul]
        simp only [integral_const, probReal_univ, one_smul]
        change (∫ ω, f ω ^ 2 ∂μ) - (2 * m) * m + m ^ 2 = _
        ring
  rw [heq] at hn
  linarith

theorem secondMoment_sq_le_fourthMoment
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Ω → Matrix ι ι ℂ) (z : ℂ)
    (h2 : Integrable (fun ω => ‖characteristicDeterminant (A ω) z‖ ^ 2) μ)
    (h4 : Integrable (fun ω => ‖characteristicDeterminant (A ω) z‖ ^ 4) μ) :
    secondMoment μ A z ^ 2 ≤ fourthMoment μ A z := by
  have h := integral_sq_le_integral_square h2 (by
    simpa only [← pow_mul] using h4)
  simpa only [secondMoment, fourthMoment, ← pow_mul, show 2 * 2 = 4 from rfl] using h

theorem normalized_log_moment_inequality {N : ℕ}
    {M F : ℝ} (hM : 0 < M) (hMF : M ^ 2 ≤ F) :
    2 * (Real.log M / N) ≤ Real.log F / N := by
  have hlog := Real.log_le_log (sq_pos_of_pos hM) hMF
  rw [Real.log_pow] at hlog
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hdiv := div_le_div_of_nonneg_right hlog hn
  norm_num only [Nat.cast_ofNat, mul_div_assoc] at hdiv
  exact hdiv

theorem momentRatio_nonneg {N : ℕ} {M F : ℝ} (hM : 0 < M) (hMF : M ^ 2 ≤ F) :
    0 ≤ momentRatio N M F := by
  apply div_nonneg
  · apply Real.log_nonneg
    exact (one_le_div (sq_pos_of_pos hM)).mpr hMF
  · exact Nat.cast_nonneg _

end EllipticLaw
