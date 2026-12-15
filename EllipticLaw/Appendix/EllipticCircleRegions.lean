module

public import EllipticLaw.Appendix.EllipticCircleRoots

/-! # Inner and outer radial regions of the elliptic circle average -/

@[expose] public section
noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem samplingFraction_mul_real (ρ c : ℝ) (z : ℂ) :
    samplingFraction ρ ((c:ℂ)*z) = c^2*samplingFraction ρ z := by
  simp only [samplingFraction,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,zero_add,mul_pow]
  ring

theorem samplingFraction_div_real (ρ r : ℝ) (z : ℂ) :
    samplingFraction ρ (z/(r:ℂ)) = samplingFraction ρ z/r^2 := by
  rw [div_eq_mul_inv,mul_comm z,← Complex.ofReal_inv,samplingFraction_mul_real]
  simp only [inv_pow,div_eq_mul_inv]
  ring

theorem ellipticOuterRoot_Joukowski {ρ r : ℝ} (hr : 0 < r) (z g : ℂ) (hg : g ≠ 0)
    (hquad : ((ρ*r^2:ℝ):ℂ)*g^2-z*g+1 = 0) :
    z/(r:ℂ) = ellipticOuterRoot r g+(ρ:ℂ)/ellipticOuterRoot r g := by
  obtain ⟨hSum,hProd⟩ := elliptic_circle_roots hr z g hg hquad
  have ha : ellipticOuterRoot r g ≠ 0 := inv_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hg)
  have hb : ellipticInnerRoot ρ r g = (ρ:ℂ)/ellipticOuterRoot r g := by
    apply (eq_div_iff ha).mpr
    rw [mul_comm]
    exact hProd
  rw [← hb]
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr hr.ne')).mpr (by rw [mul_comm]; exact hSum.symm)

theorem elliptic_circle_outside_iff {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    (z g : ℂ) (hg : g ≠ 0) (hquad : ((ρ*r^2:ℝ):ℂ)*g^2-z*g+1 = 0)
    (hBranch : Real.sqrt (ρ*r^2)*‖g‖ < 1) :
    r*‖g‖ ≤ 1 ↔ r^2 ≤ samplingFraction ρ z := by
  have hLarge := (elliptic_circle_roots_branch hρ hρ1 hr g hg hBranch).1
  have hT : 0 < r*‖g‖ := mul_pos hr (norm_pos_iff.mpr hg)
  have hGate := samplingFraction_Joukowski_lt_one hρ hρ1 hLarge
  rw [← ellipticOuterRoot_Joukowski hr z g hg hquad,samplingFraction_div_real,
    ellipticOuterRoot_norm hr,inv_lt_one₀ hT,div_lt_one (sq_pos_of_pos hr)] at hGate
  rw [← not_lt,← not_lt]
  exact not_congr hGate.symm

theorem elliptic_circle_inside_iff {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    (z g : ℂ) (hg : g ≠ 0) (hquad : ((ρ*r^2:ℝ):ℂ)*g^2-z*g+1 = 0)
    (hBranch : Real.sqrt (ρ*r^2)*‖g‖ < 1) :
    ‖ellipticOuterRoot r g‖ ≤ 1 ↔ samplingFraction ρ z ≤ r^2 := by
  have hLarge := (elliptic_circle_roots_branch hρ hρ1 hr g hg hBranch).1
  have hGate := samplingFraction_Joukowski_le_one hρ hρ1 hLarge
  rw [← ellipticOuterRoot_Joukowski hr z g hg hquad,samplingFraction_div_real,
    div_le_one (sq_pos_of_pos hr)] at hGate
  exact hGate.symm

theorem elliptic_circleAverage_outside {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    (z g : ℂ) (hg : g ≠ 0) (hquad : ((ρ*r^2:ℝ):ℂ)*g^2-z*g+1 = 0)
    (hBranch : Real.sqrt (ρ*r^2)*‖g‖ < 1) (hOutside : r^2 ≤ samplingFraction ρ z) :
    Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖) 0 r = -Real.log ‖g‖ := by
  rw [elliptic_circleAverage_branch hρ hρ1 hr z g hg hquad hBranch,
    ite_eq_left ((elliptic_circle_outside_iff hρ hρ1 hr z g hg hquad hBranch).mpr hOutside)]

theorem elliptic_circleAverage_inside {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    (z g : ℂ) (hg : g ≠ 0) (hquad : ((ρ*r^2:ℝ):ℂ)*g^2-z*g+1 = 0)
    (hBranch : Real.sqrt (ρ*r^2)*‖g‖ < 1) (hInside : samplingFraction ρ z ≤ r^2) :
    Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖) 0 r = Real.log r := by
  obtain ⟨hSum,hProd⟩ := elliptic_circle_roots hr z g hg hquad
  have hOuter := (elliptic_circle_inside_iff hρ hρ1 hr z g hg hquad hBranch).mpr hInside
  have hInner := (elliptic_circle_roots_branch hρ hρ1 hr g hg hBranch).2.le
  rw [ellipse_circleAverage_factorized ρ hr z _ _ hSum hProd,max_eq_left hOuter,max_eq_left hInner,
    Real.log_one,add_zero,add_zero]

end EllipticLaw
