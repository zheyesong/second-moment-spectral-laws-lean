module

public import EllipticLaw.Appendix.BoundedSupportMGF
public import EllipticLaw.Appendix.HerbstDifferentialInequality

/-! # Herbst's exponential moment bound from the proved log-Sobolev inequality -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem half_exponential_square (u : ℝ) : Real.exp (u / 2) ^ 2 = Real.exp u := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem half_exponential_gradient_square {d : ℕ} {F : Coordinates d → ℝ}
    (hF : ContDiff ℝ 1 F) (t : ℝ) (x : Coordinates d) :
    ‖fderiv ℝ (fun y => Real.exp (t * F y / 2)) x‖ ^ 2 =
      (t ^ 2 / 4) * Real.exp (t * F x) * ‖fderiv ℝ F x‖ ^ 2 := by
  have hD := ((hF.differentiable (by norm_num) x).hasFDerivAt.const_mul (t / 2)).exp
  have he : (fun y => Real.exp (t * F y / 2)) = (fun y => Real.exp ((t / 2) * F y)) := by
    funext y
    congr 1
    ring
  rw [he, hD.fderiv, norm_smul, norm_smul, mul_pow, mul_pow]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [show t / 2 * F x = t * F x / 2 by ring, half_exponential_square]
  ring

theorem HasLogSobolev.exponential_entropy_bound {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C L : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C)
    {F : Coordinates d → ℝ} (hF : ContDiff ℝ 1 F)
    (hL : ∀ᵐ x ∂μ, ‖fderiv ℝ F x‖ ≤ L) (t : ℝ) :
    functionalEntropy μ (fun x => Real.exp (t * F x)) ≤
      (C * L ^ 2 / 4) * t ^ 2 * mgf F μ t := by
  let h : Coordinates d → ℝ := fun x => Real.exp (t * F x / 2)
  have hh : ContDiff ℝ 1 h := ((contDiff_const.mul hF).div_const 2).exp
  have he : Continuous (fun x => ‖fderiv ℝ h x‖ ^ 2) :=
    (hh.continuous_fderiv (by norm_num)).norm.pow 2
  have hr : Continuous (fun x => (t ^ 2 / 4) * L ^ 2 * Real.exp (t * F x)) := by
    fun_prop
  have henergy := integral_mono_ae (continuous_integrable_of_ae_norm_le μ hs he)
    (continuous_integrable_of_ae_norm_le μ hs hr) (show ∀ᵐ x ∂μ,
      ‖fderiv ℝ h x‖ ^ 2 ≤ (t ^ 2 / 4) * L ^ 2 * Real.exp (t * F x) from by
        filter_upwards [hL] with x hx
        dsimp only [h]
        rw [half_exponential_gradient_square hF]
        have hb := pow_le_pow_left₀ (norm_nonneg (fderiv ℝ F x)) hx 2
        nlinarith [mul_nonneg (show 0 ≤ t ^ 2 / 4 by positivity) (Real.exp_nonneg (t * F x))])
  have hLS := hLSI.2 h hh
  have hsquare : (fun x => h x ^ 2) = (fun x => Real.exp (t * F x)) :=
    funext (fun x => half_exponential_square (t * F x))
  rw [hsquare] at hLS
  have hb := hLS.trans (mul_le_mul_of_nonneg_left henergy hLSI.1)
  simpa only [integral_const_mul, mgf, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
    using hb

theorem HasLogSobolev.log_mgf_bound {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C L : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C)
    {F : Coordinates d → ℝ} (hF : ContDiff ℝ 1 F)
    (hL : ∀ᵐ x ∂μ, ‖fderiv ℝ F x‖ ≤ L) (t : ℝ) :
    Real.log (mgf F μ t) ≤ t * (∫ x, F x ∂μ) + (C * L ^ 2 / 4) * t ^ 2 := by
  let ψ : ℝ → ℝ := fun s => Real.log (mgf F μ s)
  let ψ' : ℝ → ℝ := fun s => (∫ x, F x * Real.exp (s * F x) ∂μ) / mgf F μ s
  have hD : ∀ s, HasDerivAt ψ (ψ' s) s :=
    continuous_bounded_support_log_mgf_hasDerivAt μ hs hF.continuous
  have hineq : ∀ s, s * ψ' s - ψ s ≤ (C * L ^ 2 / 4) * s ^ 2 := by
    intro s
    have hM : 0 < mgf F μ s := mgf_pos
      (continuous_integrable_of_ae_norm_le μ hs ((continuous_const.mul hF.continuous).rexp))
    have hh := hLSI.exponential_entropy_bound μ hs hF hL s
    rw [continuous_bounded_support_exponential_entropy μ hs hF.continuous] at hh
    dsimp only [ψ, ψ']
    rw [show s * ((∫ x, F x * Real.exp (s * F x) ∂μ) / mgf F μ s) - Real.log (mgf F μ s) =
      (s * (∫ x, F x * Real.exp (s * F x) ∂μ) - mgf F μ s * Real.log (mgf F μ s)) / mgf F μ s by
        field_simp
    , div_le_iff₀ hM]
    exact hh
  have hh := herbst_differential_bound_all ψ ψ' hD (by simp [ψ]) (C * L ^ 2 / 4) hineq t
  simpa only [ψ, ψ', zero_mul, mul_zero, Real.exp_zero, mul_one, mgf_zero, div_one, mul_comm] using! hh

end EllipticLaw
