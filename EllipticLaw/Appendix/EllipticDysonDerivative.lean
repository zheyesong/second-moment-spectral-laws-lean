module

public import EllipticLaw.Appendix.EllipticDysonContinuity
public import EllipticLaw.Appendix.QuadraticEnvelopeDerivative

/-! # The height derivative of the Dyson variational potential -/

@[expose] public section
noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def ellipticDysonHeightCoefficient (ρ : ℝ) (z : ℂ) (η : ℝ) : ℝ :=
  ellipticDysonParameter ρ z η/(2*(1-ellipticDysonParameter ρ z η))

theorem ellipticDysonHeightCoefficient_continuousAt {ρ η : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) (z : ℂ) :
    ContinuousAt (ellipticDysonHeightCoefficient ρ z) η := by
  have hc := ellipticDysonParameter_continuousAt hρ hρ1 hη z
  have hr := ellipticDysonParameter_spec hρ hρ1 hη z
  exact hc.div (continuousAt_const.mul (continuousAt_const.sub hc))
    (mul_ne_zero (by norm_num) (sub_pos.mpr hr.1.2).ne')

theorem ellipticDysonPotential_height_trial {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z : ℂ) (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    ellipticDysonPotential ρ z t ≤ ellipticDysonPotential ρ z s+
      (t^2-s^2)*ellipticDysonHeightCoefficient ρ z s := by
  have hr := ellipticDysonParameter_spec hρ hρ1 hs z
  have hh := ellipticDysonObjective_minimum hρ hρ1 ht z (ellipticDysonParameter ρ z s) hr.1
  convert hh using 1
  unfold ellipticDysonPotential ellipticDysonObjective ellipticDysonHeightCoefficient
  ring

theorem hasDerivAt_ellipticDysonPotential {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) :
    HasDerivAt (ellipticDysonPotential ρ z) (ellipticDysonV ρ z η) η := by
  have hh := hasDerivAt_quadratic_envelope (ellipticDysonPotential ρ z)
    (ellipticDysonHeightCoefficient ρ z) hη
    (ellipticDysonHeightCoefficient_continuousAt hρ hρ1 hη z)
    (fun t ht s hs => ellipticDysonPotential_height_trial hρ hρ1 z t s ht hs)
  convert hh using 1
  unfold ellipticDysonHeightCoefficient ellipticDysonV
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end EllipticLaw
