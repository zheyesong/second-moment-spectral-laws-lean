module

public import EllipticLaw.Appendix.EllipseRadialIntegral
public import EllipticLaw.Appendix.EllipticCircleRegions
public import EllipticLaw.Appendix.SemicircleRadialPrimitive
public import EllipticLaw.Appendix.SemicircleQuadraticBranch

/-! # Exact exterior ellipse potential by radial integration of the semicircle primitive -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem semicircleRadialPrimitive_continuous (b : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (semicircleRadialPrimitive b z) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have hU := hasDerivAt_scaledRealLogPotential (semicircleMeasure b) (semicircleScale_nonneg b)
    (ae_semicircleMeasure_abs_le b) hz r
  exact (((hasDerivAt_id r).pow 2).mul hU).continuousAt

theorem nonreal_not_mem_focal {z : ℂ} (hz : z.im ≠ 0) (b : ℝ) : z ∉ focalSegment b :=
  fun h => hz h.1

theorem integral_elliptic_radial_outside {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hR : 0 ≤ R) (hR1 : R ≤ 1) {z : ℂ} (hz : z.im ≠ 0)
    (hOutside : R^2 ≤ samplingFraction ρ z) :
    (∫ r in (0:ℝ)..R, r*(2*Real.pi)*Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖) 0 r) =
      Real.pi*(R^2*semicirclePotential (ρ*R^2) z) := by
  have hi := intervalIntegrable_radial_circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖)
    (by fun_prop) hR (ellipseStretch_log_integrableOn_ball hρ hρ1 hR1 z)
  have hDeriv (r : ℝ) (hr : r ∈ Set.Ioo 0 R) :
      HasDerivAt (fun t => Real.pi*semicircleRadialPrimitive ρ z t)
        (r*(2*Real.pi)*Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖) 0 r) r := by
    obtain ⟨g,hg,hquad,hBranch⟩ := exists_semicircle_exterior_branch (mul_nonneg hρ (sq_nonneg r)) z (nonreal_not_mem_focal hz _)
    have hRadOutside : r^2 ≤ samplingFraction ρ z := by
      have hsq := pow_le_pow_left₀ hr.1.le hr.2.le 2
      exact hsq.trans hOutside
    have hA := elliptic_circleAverage_outside hρ hρ1 hr.1 z g hg hquad hBranch hRadOutside
    have hd := (hasDerivAt_semicircleRadialPrimitive hρ hr.1.le hz g hg hquad hBranch).const_mul Real.pi
    rw [hA]
    convert hd using 1 <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    ((continuous_const.mul (semicircleRadialPrimitive_continuous ρ hz)).continuousOn) hDeriv hi
  dsimp only [Pi.mul_apply] at hFTC
  rw [semicircleRadialPrimitive_value hρ hR,semicircleRadialPrimitive_zero,mul_zero,sub_zero] at hFTC
  exact hFTC

theorem horizontalEllipticPotential_exterior_nonreal {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {z : ℂ} (hz : z.im ≠ 0) (hOutside : 1 ≤ samplingFraction ρ z) :
    horizontalEllipticPotential ρ z = semicirclePotential ρ z := by
  rw [horizontalEllipticPotential_radial hρ hρ1]
  have hi := integral_elliptic_radial_outside hρ hρ1 (R := 1) zero_le_one le_rfl hz (by simpa using hOutside)
  norm_num only [one_pow,mul_one,one_mul] at hi
  rw [hi]
  exact mul_div_cancel_left₀ _ Real.pi_ne_zero

end EllipticLaw
