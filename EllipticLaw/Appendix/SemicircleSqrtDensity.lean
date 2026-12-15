module

public import EllipticLaw.Appendix.SemicircleBetaDensity

/-! # The positive square-root Beta law as a concrete density -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def positiveSemicircleDensity (u : ℝ) : ℝ := (4 / Real.pi) * Real.sqrt (1 - u ^ 2)

theorem positiveSemicircleDensity_nonneg (u : ℝ) : 0 ≤ positiveSemicircleDensity u :=
  mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (Real.sqrt_nonneg _)

@[fun_prop] theorem positiveSemicircleDensity_measurable : Measurable positiveSemicircleDensity := by
  unfold positiveSemicircleDensity
  fun_prop

theorem lintegral_sqrt_semicircleSquareLaw (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g (Real.sqrt x) ∂semicircleSquareLaw) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (positiveSemicircleDensity u) * g u := by
  have hzero : (∫⁻ x in (Set.Ioo (0 : ℝ) 1)ᶜ,
      betaPDF (1 / 2) (3 / 2) x * g (Real.sqrt x)) = 0 := by
    apply setLIntegral_eq_zero measurableSet_Ioo.compl
    intro x hx
    have hn : ¬ (0 < x ∧ x < 1) := hx
    simp [betaPDF, betaPDFReal, hn]
  have hd : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * u) (Set.Ioo (0 : ℝ) 1) u := by
    intro u hu
    simpa using! ((hasDerivAt_id u).pow 2).hasDerivWithinAt
  calc
    _ = ∫⁻ x, betaPDF (1 / 2) (3 / 2) x * g (Real.sqrt x) := by
      change (∫⁻ x, g (Real.sqrt x) ∂volume.withDensity (betaPDF (1 / 2) (3 / 2))) = _
      exact lintegral_withDensity_eq_lintegral_mul volume (betaPDF_measurable _ _)
        (hg.comp (by fun_prop : Measurable Real.sqrt))
    _ = ∫⁻ x in Set.Ioo (0 : ℝ) 1, betaPDF (1 / 2) (3 / 2) x * g (Real.sqrt x) := by
      rw [← lintegral_add_compl _ measurableSet_Ioo, hzero, add_zero]
    _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal |2 * u| * (betaPDF (1 / 2) (3 / 2) (u ^ 2) * g (Real.sqrt (u ^ 2))) := by
      conv_lhs => rw [← square_image_unit_Ioo]
      exact lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd
        square_injOn_unit_Ioo _
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      rw [Real.sqrt_sq_eq_abs, abs_of_pos hu.1, abs_of_pos (mul_pos (by norm_num) hu.1),
        betaPDF, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hu.1.le),
        beta_half_density_square_jacobian hu.1 hu.2]
      rfl

theorem map_sqrt_semicircleSquareLaw :
    Measure.map Real.sqrt semicircleSquareLaw =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        (fun u => ENNReal.ofReal (positiveSemicircleDensity u)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (by fun_prop : Measurable Real.sqrt),
    lintegral_withDensity_eq_lintegral_mul _
      (by fun_prop : Measurable (fun u => ENNReal.ofReal (positiveSemicircleDensity u))) hg]
  exact lintegral_sqrt_semicircleSquareLaw g hg

end EllipticLaw
