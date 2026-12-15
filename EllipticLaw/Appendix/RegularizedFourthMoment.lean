module

public import EllipticLaw.Appendix.LogSobolevConcentration

/-! # Section 3.2: the finite-size LSI estimate behind Lemma 3.3 -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem HasLogSobolev.log_mgf_bound_of_gradient_square {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C G : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C) (hG : 0 ≤ G)
    {F : Coordinates d → ℝ} (hF : ContDiff ℝ 1 F)
    (hgrad : ∀ᵐ x ∂μ, ‖fderiv ℝ F x‖ ^ 2 ≤ G) (t : ℝ) :
    Real.log (mgf F μ t) ≤ t * (∫ x, F x ∂μ) + C * G * t ^ 2 / 4 := by
  have hL : ∀ᵐ x ∂μ, ‖fderiv ℝ F x‖ ≤ Real.sqrt G := by
    filter_upwards [hgrad] with x hx
    exact (Real.le_sqrt (norm_nonneg _) hG).mpr hx
  have hh := hLSI.log_mgf_bound μ hs hF hL t
  rw [Real.sq_sqrt hG] at hh
  convert hh using 1
  ring

theorem regularized_fourthMoment_log_bound {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C G N : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C) (hG : 0 ≤ G)
    {R : Coordinates d → ℝ} (hR : ContDiff ℝ 1 R)
    (hgrad : ∀ᵐ x ∂μ, ‖fderiv ℝ R x‖ ^ 2 ≤ G)
    {D : Coordinates d → ℂ} (hD : Continuous D)
    (hdom : ∀ᵐ x ∂μ, ‖D x‖ ≤ Real.exp (N * R x))
    (hpositive : 0 < ∫ x, ‖D x‖ ^ 4 ∂μ) :
    Real.log (∫ x, ‖D x‖ ^ 4 ∂μ) ≤
      4 * N * (∫ x, R x ∂μ) + 4 * C * N ^ 2 * G := by
  have hiD : Integrable (fun x => ‖D x‖ ^ 4) μ :=
    continuous_integrable_of_ae_norm_le μ hs (hD.norm.pow 4)
  have hiR : Integrable (fun x => Real.exp ((4 * N) * R x)) μ :=
    continuous_integrable_of_ae_norm_le μ hs ((continuous_const.mul hR.continuous).rexp)
  have hb : (∫ x, ‖D x‖ ^ 4 ∂μ) ≤ mgf R μ (4 * N) := by
    apply integral_mono_ae hiD hiR
    filter_upwards [hdom] with x hx
    have hp := pow_le_pow_left₀ (norm_nonneg (D x)) hx 4
    have he : Real.exp (N * R x) ^ 4 = Real.exp ((4 * N) * R x) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rwa [he] at hp
  have hlog := Real.log_le_log hpositive hb
  have hh := hLSI.log_mgf_bound_of_gradient_square μ hs hG hR hgrad (4 * N)
  apply (hlog.trans hh).trans_eq
  ring

theorem regularized_fourthMoment_normalized_bound {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C K ε η N : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hη : 0 < η) (hN : 0 < N)
    {R : Coordinates d → ℝ} (hR : ContDiff ℝ 1 R)
    (hgrad : ∀ᵐ x ∂μ, ‖fderiv ℝ R x‖ ^ 2 ≤ K * ε / (N * η ^ 2))
    {D : Coordinates d → ℂ} (hD : Continuous D)
    (hdom : ∀ᵐ x ∂μ, ‖D x‖ ≤ Real.exp (N * R x))
    (hpositive : 0 < ∫ x, ‖D x‖ ^ 4 ∂μ) :
    Real.log (∫ x, ‖D x‖ ^ 4 ∂μ) / N ≤
      4 * (∫ x, R x ∂μ) + 4 * C * K * ε / η ^ 2 := by
  have hh := regularized_fourthMoment_log_bound μ hs hLSI
    (show 0 ≤ K * ε / (N * η ^ 2) by positivity) hR hgrad hD hdom hpositive
  apply (div_le_iff₀ hN).mpr
  apply hh.trans_eq
  field_simp

end EllipticLaw
