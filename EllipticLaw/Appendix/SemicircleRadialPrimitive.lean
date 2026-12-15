module

public import EllipticLaw.Appendix.ScaledLogPotentialDerivative
public import EllipticLaw.Appendix.SemicircleCauchyTransform

/-! # A radial primitive for the exterior elliptic circle averages -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem semicircleMeasure_scale {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (semicircleMeasure b).map (fun x => r*x) = semicircleMeasure (b*r^2) := by
  have hScale : semicircleScale (b*r^2) = r*semicircleScale b := by
    rw [semicircleScale,semicircleScale,Real.sqrt_mul hb,Real.sqrt_sq hr]
    ring
  rw [semicircleMeasure_eq_map_unit,Measure.map_map (by fun_prop) (by fun_prop),semicircleMeasure_eq_map_unit]
  congr 1
  funext x
  simp only [Function.comp_apply,hScale]
  ring

theorem semicircle_scaledLogPotential {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (z : ℂ) :
    scaledRealLogPotential (semicircleMeasure b) z r = semicirclePotential (b*r^2) z := by
  unfold semicirclePotential scaledRealLogPotential
  rw [← semicircleMeasure_scale hb hr,integral_map (by fun_prop)
    (by fun_prop : Measurable (fun x : ℝ => Real.log ‖z-(x:ℂ)‖)).aestronglyMeasurable]

theorem semicircle_scaledCauchyTransform {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (z : ℂ) :
    (∫ x : ℝ, (z-(r*x:ℝ))⁻¹ ∂semicircleMeasure b) = semicircleCauchyTransform (b*r^2) z := by
  unfold semicircleCauchyTransform
  rw [← semicircleMeasure_scale hb hr,integral_map (by fun_prop)
    (by fun_prop : Measurable (fun x : ℝ => (z-(x:ℂ))⁻¹)).aestronglyMeasurable]

def semicircleRadialPrimitive (b : ℝ) (z : ℂ) (r : ℝ) : ℝ :=
  r^2*scaledRealLogPotential (semicircleMeasure b) z r

theorem semicircleRadialPrimitive_value {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (z : ℂ) :
    semicircleRadialPrimitive b z r = r^2*semicirclePotential (b*r^2) z := by
  rw [semicircleRadialPrimitive,semicircle_scaledLogPotential hb hr]

@[simp] theorem semicircleRadialPrimitive_zero (b : ℝ) (z : ℂ) : semicircleRadialPrimitive b z 0 = 0 := by
  simp [semicircleRadialPrimitive]

theorem semicircle_scaled_kernel_fraction_integrable (b r : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun x : ℝ => -(x:ℂ)/(z-(r*x:ℝ))) (semicircleMeasure b) := by
  apply (integrable_const (semicircleScale b/|z.im|)).mono'
    (by fun_prop : Measurable (fun x : ℝ => -(x:ℂ)/(z-(r*x:ℝ)))).aestronglyMeasurable
  filter_upwards [ae_semicircleMeasure_abs_le b] with x hx
  rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  exact div_le_div₀ (semicircleScale_nonneg b) hx (abs_pos.mpr hz) (nonreal_sub_real_norm_lower hz (r*x))

theorem semicircle_scaled_kernel_inverse_integrable (b r : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun x : ℝ => (z-(r*x:ℝ))⁻¹) (semicircleMeasure b) := by
  apply (integrable_const (1/|z.im|)).mono'
    (by fun_prop : Measurable (fun x : ℝ => (z-(r*x:ℝ))⁻¹)).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [norm_inv,one_div]
  exact (inv_le_inv₀ ((abs_pos.mpr hz).trans_le (nonreal_sub_real_norm_lower hz (r*x))) (abs_pos.mpr hz)).mpr
    (nonreal_sub_real_norm_lower hz (r*x))

theorem semicircle_scaled_derivative_identity {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    {z : ℂ} (hz : z.im ≠ 0) :
    r*(∫ x : ℝ, (-(x:ℂ)/(z-(r*x:ℝ))).re ∂semicircleMeasure b) =
      (1-z*semicircleCauchyTransform (b*r^2) z).re := by
  have hi := semicircle_scaled_kernel_fraction_integrable b r hz
  have hInv := semicircle_scaled_kernel_inverse_integrable b r hz
  have hPt (x : ℝ) : (r:ℂ)*(-(x:ℂ)/(z-(r*x:ℝ))) = 1-z*(z-(r*x:ℝ))⁻¹ := by
    have hn := complex_nonreal_sub_real_ne_zero hz (r*x)
    rw [← div_eq_mul_inv]
    field_simp
    push_cast
    ring
  have hC : (r:ℂ)*(∫ x : ℝ, -(x:ℂ)/(z-(r*x:ℝ)) ∂semicircleMeasure b) =
      1-z*semicircleCauchyTransform (b*r^2) z := by
    calc
      _ = ∫ x : ℝ, (r:ℂ)*(-(x:ℂ)/(z-(r*x:ℝ))) ∂semicircleMeasure b := (integral_const_mul _ _).symm
      _ = ∫ x : ℝ, 1-z*(z-(r*x:ℝ))⁻¹ ∂semicircleMeasure b := integral_congr_ae (ae_of_all _ hPt)
      _ = _ := by
        rw [integral_sub (integrable_const _) (hInv.const_mul z),integral_const,probReal_univ,one_smul,
          integral_const_mul,semicircle_scaledCauchyTransform hb hr]
  have hRe : (∫ x : ℝ, (-(x:ℂ)/(z-(r*x:ℝ))).re ∂semicircleMeasure b) =
      (∫ x : ℝ, -(x:ℂ)/(z-(r*x:ℝ)) ∂semicircleMeasure b).re := by
    simpa only [RCLike.re_eq_complex_re] using! integral_re hi
  rw [hRe]
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using congrArg Complex.re hC

theorem hasDerivAt_semicircleRadialPrimitive {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    {z : ℂ} (hz : z.im ≠ 0) (g : ℂ) (hg : g ≠ 0)
    (hquad : ((b*r^2:ℝ):ℂ)*g^2-z*g+1 = 0) (hBranch : Real.sqrt (b*r^2)*‖g‖ < 1) :
    HasDerivAt (semicircleRadialPrimitive b z) (2*r*(-Real.log ‖g‖)) r := by
  have hU := hasDerivAt_scaledRealLogPotential (semicircleMeasure b) (semicircleScale_nonneg b)
    (ae_semicircleMeasure_abs_le b) hz r
  have hF := ((hasDerivAt_id r).pow 2).mul hU
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hF
  have hD := semicircle_scaled_derivative_identity hb hr hz
  rw [semicircleCauchyTransform_exterior_formula (mul_nonneg hb (sq_nonneg r)) z g hg hquad hBranch] at hD
  have hFormula := semicirclePotential_exterior_formula (mul_nonneg hb (sq_nonneg r)) z g hg hquad hBranch
  have hzg : z*g = ((b*r^2:ℝ):ℂ)*g^2+1 := by linear_combination -hquad
  have hUI : 2*scaledRealLogPotential (semicircleMeasure b) z r+(1-z*g).re = -2*Real.log ‖g‖ := by
    rw [semicircle_scaledLogPotential hb hr,hFormula,hzg]
    simp only [exteriorSemicircleFormula,Complex.add_re,Complex.sub_re,Complex.one_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have hCoeff : 2*r*(-Real.log ‖g‖) = 2*r*scaledRealLogPotential (semicircleMeasure b) z r+
      r^2*(∫ x : ℝ, (-(x:ℂ)/(z-(r*x:ℝ))).re ∂semicircleMeasure b) := by
    linear_combination -r*hD-r*hUI
  rw [hCoeff]
  exact hF

end EllipticLaw
