module

public import EllipticLaw.Appendix.EllipticDysonInfinity
public import EllipticLaw.Appendix.EllipticDysonHeightError

/-! # Identification of a potential from the Dyson resolvent

The height derivative and normalization at infinity uniquely identify the
potential, and therefore imply the exact ellipse height-error estimate.
-/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ellipticDysonPotential_unique {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z : ℂ) (F : ℝ → ℝ)
    (hder : ∀ η : ℝ, 0 < η → HasDerivAt F (ellipticDysonV ρ z η) η)
    (hinfty : Tendsto (fun η => F η-Real.log η) atTop (nhds 0))
    (η : ℝ) (hη : 0 < η) : F η = ellipticDysonPotential ρ z η := by
  have hd (t : ℝ) (ht : t ∈ Set.Ioi (0:ℝ)) :
      HasDerivAt (fun t => F t-ellipticDysonPotential ρ z t) 0 t := by
    convert (hder t ht).sub (hasDerivAt_ellipticDysonPotential hρ hρ1 ht z) using 1
    simp
  have hconst (t : ℝ) (ht : 0 < t) :
      F η-ellipticDysonPotential ρ z η = F t-ellipticDysonPotential ρ z t :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) hη ht
  have hh : Tendsto (fun t => F t-ellipticDysonPotential ρ z t) atTop (nhds 0) := by
    have hv := hinfty.sub (ellipticDysonPotential_infinity hρ hρ1 z)
    convert hv using 1
    · ext t
      ring
    · simp
  have hEq : (fun t => F t-ellipticDysonPotential ρ z t) =ᶠ[atTop]
      (fun _ => F η-ellipticDysonPotential ρ z η) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (hconst t ht).symm
  have hz := tendsto_nhds_unique (hh.congr' hEq) tendsto_const_nhds
  exact sub_eq_zero.mp hz.symm

theorem ellipticDyson_derivative_height_error {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z : ℂ) (F : ℝ → ℝ)
    (hder : ∀ η : ℝ, 0 < η → HasDerivAt F (ellipticDysonV ρ z η) η)
    (hinfty : Tendsto (fun η => F η-Real.log η) atTop (nhds 0))
    (η : ℝ) (hη : 0 < η) :
    horizontalEllipticPotential ρ z ≤ F η ∧ F η ≤ horizontalEllipticPotential ρ z+η := by
  rw [ellipticDysonPotential_unique hρ hρ1 z F hder hinfty η hη]
  exact ⟨ellipticDysonPotential_lower hρ hρ1 hη z,ellipticDysonPotential_upper hρ hρ1 hη z⟩

end EllipticLaw
