module

public import EllipticLaw.Section4.DiniEnvelope
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The logarithmic change of variables in a Dini tail integral -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def diniRadius (δ t : ℝ) : ℝ := δ * Real.exp (-t)

theorem diniRadius_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 < diniRadius δ t := by
  unfold diniRadius
  positivity

theorem diniRadius_hasDerivAt (δ t : ℝ) :
    HasDerivAt (diniRadius δ) (-diniRadius δ t) t := by
  convert ((hasDerivAt_id t).neg.exp).const_mul δ using 1 <;> first | rfl | dsimp [diniRadius]; ring

theorem diniRadius_injective {δ : ℝ} (hδ : 0 < δ) : Function.Injective (diniRadius δ) := by
  intro s t h
  have hh := mul_left_cancel₀ hδ.ne' h
  have he := Real.exp_injective hh
  exact neg_injective he

theorem diniRadius_image_Ioi {δ : ℝ} (hδ : 0 < δ) :
    diniRadius δ '' Set.Ioi 0 = Set.Ioo 0 δ := by
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨diniRadius_pos hδ t, ?_⟩
    change δ * Real.exp (-t) < δ
    have hh : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hh hδ
  · intro hr
    refine ⟨Real.log δ - Real.log r, sub_pos.mpr (Real.log_lt_log hr.1 hr.2), ?_⟩
    unfold diniRadius
    rw [neg_sub, Real.exp_sub, Real.exp_log hr.1, Real.exp_log hδ]
    field_simp

theorem dini_exponentialTail_integrable (μ : Measure ℂ) (hD : HasDiniSmallBall μ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    IntegrableOn (fun t => concentrationFunction μ (diniRadius δ t)) (Set.Ioi 0) := by
  have hi : IntegrableOn (fun r => concentrationFunction μ r / r) (Set.Ioo 0 δ) :=
    hD.mono_set (Set.Ioo_subset_Ioo le_rfl hδ1)
  have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t (_ : t ∈ Set.Ioi (0 : ℝ)) => (diniRadius_hasDerivAt δ t).hasDerivWithinAt)
    (diniRadius_injective hδ).injOn (fun r => concentrationFunction μ r / r)
  rw [diniRadius_image_Ioi hδ] at hh
  have hj := hh.mp hi
  apply hj.congr
  filter_upwards [] with t
  change |-diniRadius δ t| * (concentrationFunction μ (diniRadius δ t) / diniRadius δ t) = _
  rw [abs_neg, abs_of_pos (diniRadius_pos hδ t)]
  field_simp [(diniRadius_pos hδ t).ne']

theorem integral_dini_exponentialTail (μ : Measure ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ t in Set.Ioi 0, concentrationFunction μ (diniRadius δ t)) = diniEnvelope μ δ := by
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t (_ : t ∈ Set.Ioi (0 : ℝ)) => (diniRadius_hasDerivAt δ t).hasDerivWithinAt)
    (diniRadius_injective hδ).injOn (fun r => concentrationFunction μ r / r)
  rw [diniRadius_image_Ioi hδ] at hh
  rw [diniEnvelope, intervalIntegral.integral_of_le hδ.le, integral_Ioc_eq_integral_Ioo, hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change _ = |-diniRadius δ t| * (concentrationFunction μ (diniRadius δ t) / diniRadius δ t)
  rw [abs_neg, abs_of_pos (diniRadius_pos hδ t)]
  field_simp [(diniRadius_pos hδ t).ne']

end EllipticLaw.Section4
