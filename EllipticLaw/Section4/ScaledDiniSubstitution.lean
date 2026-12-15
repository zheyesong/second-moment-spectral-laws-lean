module

public import EllipticLaw.Section4.SquareRootDiniSubstitution

/-! # Linear rescaling of the Dini integral -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem scaled_dini_pointwise (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    f (c * r) / r = (f (c * r) / (c * r)) * c := by
  by_cases hr : r = 0
  · simp [hr]
  · field_simp <;> ring

theorem scaled_dini_substitution (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    (∫ r in (0 : ℝ)..δ, f (c * r) / r) = ∫ r in (0 : ℝ)..(c * δ), f r / r := by
  simp_rw [scaled_dini_pointwise f hc.ne']
  have hd (r : ℝ) (_ : r ∈ Set.Ioo (min 0 δ) (max 0 δ)) : HasDerivAt (fun r : ℝ => c * r) c r := by
    simpa only [mul_one] using! (hasDerivAt_id r).const_mul c
  have hh := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun r : ℝ => f r / r) (by fun_prop : ContinuousOn (fun r : ℝ => c * r) (Set.uIcc 0 δ)) hd (fun _ _ => hc.le)
  simpa only [Function.comp_def, mul_zero] using hh

theorem scaled_dini_intervalIntegrable (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (δ : ℝ)
    (hf : IntervalIntegrable (fun r => f r / r) volume 0 (c * δ)) :
    IntervalIntegrable (fun r => f (c * r) / r) volume 0 δ := by
  have hd (r : ℝ) (_ : r ∈ Set.Ioo (min 0 δ) (max 0 δ)) : HasDerivAt (fun r : ℝ => c * r) c r := by
    simpa only [mul_one] using! (hasDerivAt_id r).const_mul c
  have hh := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := fun r : ℝ => f r / r) (by fun_prop : ContinuousOn (fun r : ℝ => c * r) (Set.uIcc 0 δ)) hd (fun _ _ => hc.le)
  simp only [Function.comp_def, mul_zero] at hh
  have hi := hh.mpr hf
  apply hi.congr
  intro r _
  exact (scaled_dini_pointwise f hc.ne' r).symm

end EllipticLaw.Section4
