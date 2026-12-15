module

public import EllipticLaw.Basic

/-! # The elementary tail integral used in logarithmic resampling -/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integral_shifted_inverse_square :
    (∫ t : ℝ in Set.Ioi 0, (t + 1) ^ (-(2 : ℝ))) = 1 := by
  have hD : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ => -(s + 1)⁻¹) ((t + 1) ^ (-(2 : ℝ))) t := by
    intro t ht
    have hne : t + 1 ≠ 0 := by have ht0 : 0 ≤ t := ht; linarith
    have ht0 : 0 ≤ t := ht
    rw [Real.rpow_neg (by linarith : 0 ≤ t + 1), Real.rpow_two]
    simpa only [Pi.neg_apply, Pi.inv_apply, id_eq, neg_neg, one_div, inv_pow,
      div_eq_mul_inv, one_mul, neg_mul] using! (((hasDerivAt_id t).add_const 1).inv hne).neg
  have hInt : IntegrableOn (fun t : ℝ => (t + 1) ^ (-(2 : ℝ))) (Set.Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num : -(1 : ℝ) < 0)
  have hLim : Tendsto (fun t : ℝ => -(t + 1)⁻¹) atTop (nhds 0) := by
    simpa only [neg_zero, Function.comp_def, id_eq] using!
      ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (nhds 0)).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).neg
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hD hInt hLim
  simpa only [zero_add, inv_one, neg_neg, zero_sub] using! hh

end EllipticLaw
