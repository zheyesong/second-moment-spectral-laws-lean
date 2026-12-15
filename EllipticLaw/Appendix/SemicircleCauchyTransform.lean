module

public import EllipticLaw.Appendix.SemicircleResolventKernel
public import EllipticLaw.Appendix.SemicirclePotentialFormula

/-! # The actual semicircle Cauchy transform is the exterior quadratic branch -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def semicircleCauchyTransform (b : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (z-(x:ℂ))⁻¹ ∂semicircleMeasure b

theorem semicircleCauchyTransform_exterior_formula {b : ℝ} (hb : 0 ≤ b) (z g : ℂ)
    (hg : g ≠ 0) (hquad : (b:ℂ)*g^2-z*g+1 = 0)
    (hbranch : Real.sqrt b*‖g‖ < 1) : semicircleCauchyTransform b z = g := by
  let r : ℂ := (Real.sqrt b:ℂ)*g
  have hr : ‖r‖ < 1 := by
    simpa only [r,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using hbranch
  have hsq : r^2 = (b:ℂ)*g^2 := by
    dsimp only [r]
    rw [mul_pow,← Complex.ofReal_pow,Real.sq_sqrt hb]
  have hprod (x : ℝ) : (z-(semicircleScale b*x:ℝ))*g = 1-2*(x:ℂ)*r+r^2 := by
    rw [hsq]
    dsimp only [r,semicircleScale]
    push_cast
    linear_combination -hquad
  have hInv (x : ℝ) : (z-(semicircleScale b*x:ℝ))⁻¹ = g*(1-2*(x:ℂ)*r+r^2)⁻¹ := by
    rw [← hprod x,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hg,one_mul]
  unfold semicircleCauchyTransform
  rw [semicircleMeasure_eq_map_unit,integral_map (by fun_prop)
    (by fun_prop : Measurable (fun x : ℝ => (z-(x:ℂ))⁻¹)).aestronglyMeasurable]
  simp_rw [hInv]
  rw [integral_const_mul,integral_unitSemicircle_resolvent_kernel hr,mul_one]

end EllipticLaw
