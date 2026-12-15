module

public import EllipticLaw.Appendix.ComplexLogNormDerivative
public import EllipticLaw.Appendix.CompactMomentConvergence
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating a compact real law's scaled logarithmic potential off the real axis -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def scaledRealLogPotential (μ : Measure ℝ) (z : ℂ) (r : ℝ) : ℝ :=
  ∫ x : ℝ, Real.log ‖z-(r*x:ℝ)‖ ∂μ

theorem complex_nonreal_sub_real_ne_zero {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : z-(x:ℂ) ≠ 0 := by
  intro he
  have hh := congrArg Complex.im he
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,sub_zero] at hh
  exact hz hh

theorem nonreal_sub_real_norm_lower {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    |z.im| ≤ ‖z-(x:ℂ)‖ := by
  simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.abs_im_le_norm (z-(x:ℂ))

theorem scaledRealLogPotential_kernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {L : ℝ} (hL : 0 ≤ L) (hSupport : ∀ᵐ x ∂μ, |x| ≤ L) {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) :
    Integrable (fun x : ℝ => Real.log ‖z-(r*x:ℝ)‖) μ := by
  apply integrable_of_continuousOn_ae_Icc μ (hSupport.mono (fun _ hx => abs_le.mp hx))
  apply ContinuousOn.log
  · fun_prop
  · intro x _
    exact norm_ne_zero_iff.mpr (complex_nonreal_sub_real_ne_zero hz (r*x))

theorem hasDerivAt_scaledRealLogPotential (μ : Measure ℝ) [IsFiniteMeasure μ]
    {L : ℝ} (hL : 0 ≤ L) (hSupport : ∀ᵐ x ∂μ, |x| ≤ L) {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) :
    HasDerivAt (scaledRealLogPotential μ z)
      (∫ x : ℝ, (-(x:ℂ)/(z-(r*x:ℝ))).re ∂μ) r := by
  have hPos : 0 < |z.im| := abs_pos.mpr hz
  have hDiff (x t : ℝ) : HasDerivAt (fun t : ℝ => Real.log ‖z-(t*x:ℝ)‖)
      (-(x:ℂ)/(z-(t*x:ℝ))).re t := by
    have hc : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hh : HasDerivAt (fun t : ℝ => z-(t*x:ℝ)) (-(x:ℂ)) t := by
      simpa only [Complex.ofReal_mul,one_mul] using (hc.mul_const (x:ℂ)).const_sub z
    exact hasDerivAt_log_norm_complex hh (complex_nonreal_sub_real_ne_zero hz (t*x))
  have hBound : ∀ᵐ (x : ℝ) ∂μ, ∀ t ∈ (Set.univ : Set ℝ),
      ‖(-(x:ℂ)/(z-(t*x:ℝ))).re‖ ≤ L/|z.im| := by
    filter_upwards [hSupport] with x hx t _
    calc
      _ ≤ ‖-(x:ℂ)/(z-(t*x:ℝ))‖ := by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (-(x:ℂ)/(z-(t*x:ℝ)))
      _ = |x|/‖z-(t*x:ℝ)‖ := by rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ L/|z.im| := div_le_div₀ hL hx hPos (nonreal_sub_real_norm_lower hz (t*x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Set.univ)
    (F := fun t (x : ℝ) => Real.log ‖z-(t*x:ℝ)‖)
    (F' := fun t (x : ℝ) => (-(x:ℂ)/(z-(t*x:ℝ))).re)
    (bound := fun _ => L/|z.im|) Filter.univ_mem
    (Eventually.of_forall (fun t => (by fun_prop : Measurable (fun x : ℝ => Real.log ‖z-(t*x:ℝ)‖)).aestronglyMeasurable))
    (scaledRealLogPotential_kernel_integrable μ hL hSupport hz r)
    ((by fun_prop : Measurable (fun x : ℝ => (-(x:ℂ)/(z-(r*x:ℝ))).re)).aestronglyMeasurable)
    hBound (integrable_const _) (ae_of_all _ (fun x t _ => hDiff x t))).2

end EllipticLaw
