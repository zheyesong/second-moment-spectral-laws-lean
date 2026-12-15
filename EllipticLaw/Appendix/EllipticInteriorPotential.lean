module

public import EllipticLaw.Appendix.EllipticExteriorPotential

/-! # Exact interior ellipse potential from its boundary sampling radius -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integral_elliptic_radial_inside {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hR : 0 < R) (hR1 : R ≤ 1) {z : ℂ} (hz : z.im ≠ 0)
    (hInside : samplingFraction ρ z ≤ R^2) :
    (∫ r in R..1, r*(2*Real.pi)*Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖) 0 r) =
      2*Real.pi*(radialLogPrimitive 1-radialLogPrimitive R) := by
  have hEq : (∫ r in R..1, r*(2*Real.pi)*Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖) 0 r) =
      ∫ r in R..1, (2*Real.pi)*(r*Real.log r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hR1] at hr
    have hr0 : 0 < r := hR.trans_le hr.1
    obtain ⟨g,hg,hquad,hBranch⟩ := exists_semicircle_exterior_branch (mul_nonneg hρ (sq_nonneg r)) z (nonreal_not_mem_focal hz _)
    have hRadInside : samplingFraction ρ z ≤ r^2 :=
      hInside.trans (pow_le_pow_left₀ hR.le hr.1 2)
    change r*(2*Real.pi)*Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖) 0 r = _
    rw [elliptic_circleAverage_inside hρ hρ1 hr0 z g hg hquad hBranch hRadInside]
    ring
  rw [hEq,intervalIntegral.integral_const_mul]
  have hLog := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR1
    continuous_radialLogPrimitive.continuousOn
    (fun r hr => hasDerivAt_radialLogPrimitive (hR.trans hr.1).ne')
    (Real.continuous_mul_log.intervalIntegrable (μ := (volume : Measure ℝ)) R 1)
  rw [hLog]

theorem horizontalEllipticPotential_interior_nonreal {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {z : ℂ} (hz : z.im ≠ 0) (hInside : samplingFraction ρ z < 1) :
    horizontalEllipticPotential ρ z = interiorPotential ρ z := by
  have hz0 : z ≠ 0 := by intro he; exact hz (by rw [he]; rfl)
  let lam := samplingFraction ρ z
  let R := Real.sqrt lam
  have hlam : 0 < lam := samplingFraction_pos hρ hρ1 hz0
  have hR : 0 < R := Real.sqrt_pos.mpr hlam
  have hR2 : R^2 = lam := Real.sq_sqrt hlam.le
  have hR1 : R ≤ 1 := by nlinarith
  let I := fun r => r*(2*Real.pi)*Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖) 0 r
  have hInt01 : IntervalIntegrable I volume 0 1 :=
    intervalIntegrable_radial_circleAverage _ (by fun_prop) zero_le_one (ellipseStretch_log_integrableOn_unitBall hρ hρ1 z)
  have hInt0R : IntervalIntegrable I volume 0 R :=
    intervalIntegrable_radial_circleAverage _ (by fun_prop) hR.le (ellipseStretch_log_integrableOn_ball hρ hρ1 hR1 z)
  have hIntR1 : IntervalIntegrable I volume R 1 := hInt0R.symm.trans hInt01
  have hSplit := intervalIntegral.integral_add_adjacent_intervals hInt0R hIntR1
  have hFirst := integral_elliptic_radial_outside hρ hρ1 hR.le hR1 hz (by rw [hR2])
  have hLast := integral_elliptic_radial_inside hρ hρ1 hR hR1 hz (by rw [hR2])
  have hPot := horizontalEllipticPotential_radial hρ hρ1 z
  have hScaled : Real.pi*horizontalEllipticPotential ρ z =
      Real.pi*(R^2*semicirclePotential (ρ*R^2) z)+2*Real.pi*(radialLogPrimitive 1-radialLogPrimitive R) := by
    change _+_ = ∫ r in (0:ℝ)..1, I r at hSplit
    rw [hFirst,hLast] at hSplit
    rw [hPot,← hSplit]
    field_simp
  have hLogR : Real.log R = Real.log lam/2 := Real.log_sqrt hlam.le
  have hForm : horizontalEllipticPotential ρ z =
      lam*semicirclePotential (ρ*lam) z-1/2-lam*Real.log lam/2+lam/2 := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    rw [hScaled]
    simp only [radialLogPrimitive,one_pow,Real.log_one,mul_zero,hR2,hLogR]
    ring
  rw [hForm]
  have hOpt := optimal_sampling_semicircle_potential_identity hρ hρ1 hz0
  change -1+lam-lam*Real.log lam+2*lam*semicirclePotential (ρ*lam) z = 2*interiorPotential ρ z at hOpt
  linarith

end EllipticLaw
