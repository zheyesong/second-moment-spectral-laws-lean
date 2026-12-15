module

public import EllipticLaw.Appendix.EllipseCircleAverage
public import EllipticLaw.Appendix.JoukowskiEllipseGeometry

/-! # The elliptic circle average in terms of the exterior semicircle branch -/

@[expose] public section
noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def ellipticOuterRoot (r : ℝ) (g : ℂ) : ℂ := ((r:ℂ)*g)⁻¹

def ellipticInnerRoot (ρ r : ℝ) (g : ℂ) : ℂ := ((ρ*r:ℝ):ℂ)*g

theorem elliptic_circle_roots {ρ r : ℝ} (hr : 0 < r) (z g : ℂ) (hg : g ≠ 0)
    (hquad : ((ρ*r^2:ℝ):ℂ)*g^2-z*g+1 = 0) :
    (r:ℂ)*(ellipticOuterRoot r g+ellipticInnerRoot ρ r g) = z ∧
      ellipticOuterRoot r g*ellipticInnerRoot ρ r g = (ρ:ℂ) := by
  have hrC : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  constructor
  · apply mul_right_cancel₀ hg
    calc
      _ = 1+((ρ*r^2:ℝ):ℂ)*g^2 := by
        unfold ellipticOuterRoot ellipticInnerRoot
        field_simp
        push_cast
        ring
      _ = z*g := by linear_combination hquad
  · unfold ellipticOuterRoot ellipticInnerRoot
    push_cast
    field_simp

theorem ellipticOuterRoot_norm {r : ℝ} (hr : 0 < r) (g : ℂ) :
    ‖ellipticOuterRoot r g‖ = (r*‖g‖)⁻¹ := by
  simp only [ellipticOuterRoot,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

theorem elliptic_circle_roots_branch {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    (g : ℂ) (hg : g ≠ 0) (hBranch : Real.sqrt (ρ*r^2)*‖g‖ < 1) :
    Real.sqrt ρ < ‖ellipticOuterRoot r g‖ ∧ ‖ellipticInnerRoot ρ r g‖ < 1 := by
  have hBranch' : Real.sqrt ρ*r*‖g‖ < 1 := by
    rwa [Real.sqrt_mul hρ,Real.sqrt_sq hr.le] at hBranch
  have hT : 0 < r*‖g‖ := mul_pos hr (norm_pos_iff.mpr hg)
  constructor
  · rw [ellipticOuterRoot_norm hr,← one_div]
    exact (lt_div_iff₀ hT).mpr (by nlinarith [hBranch'])
  · have hNorm : ‖ellipticInnerRoot ρ r g‖ = Real.sqrt ρ*(Real.sqrt ρ*r*‖g‖) := by
      simp only [ellipticInnerRoot,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hρ hr.le),abs_of_nonneg hρ,abs_of_pos hr]
      calc
        _ = (Real.sqrt ρ)^2*r*‖g‖ := by rw [Real.sq_sqrt hρ]
        _ = _ := by ring
    rw [hNorm]
    exact (mul_le_mul_of_nonneg_left hBranch'.le (Real.sqrt_nonneg ρ)).trans_lt
      (by simpa only [mul_one] using (by nlinarith [Real.sq_sqrt hρ,Real.sqrt_nonneg ρ] : Real.sqrt ρ < 1))

theorem elliptic_circleAverage_branch {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    (z g : ℂ) (hg : g ≠ 0) (hquad : ((ρ*r^2:ℝ):ℂ)*g^2-z*g+1 = 0)
    (hBranch : Real.sqrt (ρ*r^2)*‖g‖ < 1) :
    Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖) 0 r =
      if r*‖g‖ ≤ 1 then -Real.log ‖g‖ else Real.log r := by
  obtain ⟨hSum,hProd⟩ := elliptic_circle_roots hr z g hg hquad
  obtain ⟨hOuter,hInner⟩ := elliptic_circle_roots_branch hρ hρ1 hr g hg hBranch
  rw [ellipse_circleAverage_factorized ρ hr z _ _ hSum hProd,max_eq_left hInner.le,Real.log_one,add_zero,
    ellipticOuterRoot_norm hr]
  have hT : 0 < r*‖g‖ := mul_pos hr (norm_pos_iff.mpr hg)
  by_cases h : r*‖g‖ ≤ 1
  · rw [ite_eq_left h,max_eq_right ((one_le_inv₀ hT).mpr h),Real.log_inv,Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hg)]
    ring
  · rw [ite_eq_right h,max_eq_left ((inv_le_one₀ hT).mpr (by linarith)),Real.log_one,add_zero]

end EllipticLaw
