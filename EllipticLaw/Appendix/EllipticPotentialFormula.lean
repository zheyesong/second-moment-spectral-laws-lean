module

public import EllipticLaw.Appendix.EllipticInteriorPotential
public import EllipticLaw.Appendix.EllipticPotentialContinuity
public import EllipticLaw.Appendix.CompactRealPotentialContinuity
public import EllipticLaw.Appendix.VerticalNonrealApproximation

/-! # The actual normalized ellipse potential has the paper's explicit formula -/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem focalSegment_subset_ellipse {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    focalSegment ρ ⊆ ellipse ρ := by
  intro z hz
  have hA : 0 < (1+ρ)^2 := sq_pos_of_pos (by linarith)
  have hAbs : |z.re| ≤ 2*Real.sqrt ρ := abs_le.mpr ⟨hz.2.1,hz.2.2⟩
  have hSq := pow_le_pow_left₀ (abs_nonneg z.re) hAbs 2
  simp only [sq_abs,mul_pow,Real.sq_sqrt hρ] at hSq
  change z.re^2/(1+ρ)^2+z.im^2/(1-ρ)^2 < 1
  rw [hz.1,zero_pow two_ne_zero,zero_div,add_zero,div_lt_one hA]
  nlinarith [sq_pos_of_pos (show 0 < 1-ρ by linarith)]

theorem horizontalEllipticPotential_interior_formula {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {z : ℂ} (hInside : z ∈ ellipse ρ) : horizontalEllipticPotential ρ z = interiorPotential ρ z := by
  by_cases hz : z.im ≠ 0
  · exact horizontalEllipticPotential_interior_nonreal hρ hρ1 hz hInside
  · have hz0 : z.im = 0 := by simpa only [ne_eq,not_not] using hz
    have hSeq := verticalApproximation_tendsto z
    have hInsideSeq : ∀ᶠ n in atTop, verticalApproximation z n ∈ ellipse ρ :=
      hSeq.eventually ((ellipse_isOpen ρ).mem_nhds hInside)
    have hEq : (fun n => horizontalEllipticPotential ρ (verticalApproximation z n)) =ᶠ[atTop]
        (fun n => interiorPotential ρ (verticalApproximation z n)) := hInsideSeq.mono (fun n hn =>
      horizontalEllipticPotential_interior_nonreal hρ hρ1 (verticalApproximation_nonreal hz0 n) hn)
    have hU := (horizontalEllipticPotential_continuous hρ hρ1).continuousAt.tendsto.comp hSeq
    have hI : Continuous (interiorPotential ρ) := by unfold interiorPotential; fun_prop
    exact tendsto_nhds_unique (hU.congr' hEq) (hI.continuousAt.tendsto.comp hSeq)

theorem horizontalEllipticPotential_exterior_formula {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {z : ℂ} (hOutside : 1 ≤ samplingFraction ρ z) :
    horizontalEllipticPotential ρ z = semicirclePotential ρ z := by
  by_cases hz : z.im ≠ 0
  · exact horizontalEllipticPotential_exterior_nonreal hρ hρ1 hz hOutside
  · have hz0 : z.im = 0 := by simpa only [ne_eq,not_not] using hz
    have hzF : z ∉ focalSegment ρ := by
      intro hzF
      have hInside := focalSegment_subset_ellipse hρ hρ1 hzF
      exact (not_lt_of_ge hOutside) hInside
    have hSeq := verticalApproximation_tendsto z
    have hEq : (fun n => horizontalEllipticPotential ρ (verticalApproximation z n)) =ᶠ[atTop]
        (fun n => semicirclePotential ρ (verticalApproximation z n)) := Eventually.of_forall (fun n =>
      horizontalEllipticPotential_exterior_nonreal hρ hρ1 (verticalApproximation_nonreal hz0 n)
        (hOutside.trans (samplingFraction_verticalApproximation hz0 ρ n)))
    have hU := (horizontalEllipticPotential_continuous hρ hρ1).continuousAt.tendsto.comp hSeq
    exact tendsto_nhds_unique (hU.congr' hEq) ((semicirclePotential_continuousAt hρ hzF).tendsto.comp hSeq)

theorem horizontalEllipticPotential_formula {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) :
    horizontalEllipticPotential ρ z =
      if samplingFraction ρ z < 1 then interiorPotential ρ z else semicirclePotential ρ z := by
  by_cases hInside : samplingFraction ρ z < 1
  · rw [ite_eq_left hInside]
    exact horizontalEllipticPotential_interior_formula hρ hρ1 hInside
  · rw [ite_eq_right hInside]
    exact horizontalEllipticPotential_exterior_formula hρ hρ1 (le_of_not_gt hInside)

end EllipticLaw
