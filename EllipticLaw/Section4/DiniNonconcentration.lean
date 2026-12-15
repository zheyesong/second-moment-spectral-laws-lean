module

public import EllipticLaw.Section4.DiniEnvelope

/-! # The Dini condition supplies a nonconcentration scale -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem exists_dini_nonconcentration_scale (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hD : HasDiniSmallBall μ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ concentrationFunction μ r₀ ≤ 1 / 2 := by
  by_contra h
  have hQ (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 1 / 2 < concentrationFunction μ r := by
    exact lt_of_not_ge (fun hh => h ⟨r, hr.1, hr.2.le, hh⟩)
  have hi : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    apply (hD.const_mul 2).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.1.le _), Real.rpow_neg_one]
    have hh := div_le_div_of_nonneg_right (show 1 ≤ 2 * concentrationFunction μ r by linarith [hQ r hr]) hr.1.le
    simpa only [one_div, mul_div_assoc] using hh
  have hh := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hi
  norm_num at hh

end EllipticLaw.Section4
