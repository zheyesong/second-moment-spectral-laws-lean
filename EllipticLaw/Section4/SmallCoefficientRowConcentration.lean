module

public import EllipticLaw.Section4.RowProjectionCharacteristic

/-! # Shift-uniform concentration when every linear coefficient is small -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def linearDiniConstant (r₀ : ℝ) : ℝ :=
  16 * Real.sqrt (Real.pi / (r₀ ^ 2 / (8 * Real.pi ^ 2)))

theorem linearDiniConstant_nonneg (r₀ : ℝ) : 0 ≤ linearDiniConstant r₀ := by
  unfold linearDiniConstant
  positivity

theorem smallCoefficient_row_concentration {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) {r₀ : ℝ} (hr₀ : 0 < r₀) (hQ : concentrationFunction L.law r₀ ≤ 1 / 2)
    (b : ι → ℂ) (hb : ∑ j, ‖b j‖ ^ 2 = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hsmall : ∀ j, ‖b j‖ ≤ Real.sqrt r) (w : ℂ) :
    (rowMeasure L ι).real {x | ‖rowLinearForm b x - w‖ ≤ r} ≤ linearDiniConstant r₀ * Real.sqrt r := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  let s₀ := 1 / (8 * Real.sqrt r)
  have hs₀ : 0 < s₀ := by unfold s₀; positivity
  let c₀ := r₀ ^ 2 / (8 * Real.pi ^ 2)
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  obtain ⟨c, hc⟩ := exists_rowProjection_uniform_gaussian L hr₀ hQ b hb hsmall
  have hchar (s : ℝ) (hs : |s| ≤ 2 * s₀) :
      ‖charFun (rowProjectionLaw L b c) s‖ ≤ Real.exp (-c₀ * s ^ 2) := by
    apply hc s
    have hh := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 4 * Real.sqrt r)
    have he : (2 * s₀) * (4 * Real.sqrt r) = 1 := by
      dsimp only [s₀]
      field_simp
      ring
    rw [he] at hh
    exact hh.trans (by linarith [Real.pi_gt_three])
  have hh := shifted_concentration_of_local_gaussian_char_bound (rowProjectionLaw L b c)
    hs₀ hc₀ hchar (complexProjection c w)
  have hmap : Measurable (fun x => complexProjection c (rowLinearForm b x)) :=
    (complexProjection_measurable c).comp (rowLinearForm_measurable b)
  rw [rowProjectionLaw, map_measureReal_apply hmap (by measurability)] at hh
  have hradius : r ≤ s₀⁻¹ := by
    have hsq := Real.sq_sqrt hr.le
    have hle : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr1
    dsimp only [s₀]
    simp only [one_div, inv_inv]
    nlinarith [Real.sqrt_nonneg r]
  have hmono := measureReal_mono (μ := rowMeasure L ι) (s₁ := {x | ‖rowLinearForm b x - w‖ ≤ r})
    (s₂ := (fun x => complexProjection c (rowLinearForm b x)) ⁻¹'
      {y : ℝ | |y - complexProjection c w| ≤ s₀⁻¹}) (by
      intro x hx
      change |complexProjection c (rowLinearForm b x) - complexProjection c w| ≤ s₀⁻¹
      rw [← complexProjection_sub]
      exact (complexProjection_abs_le c _).trans (hx.trans hradius))
  refine hmono.trans (hh.trans_eq ?_)
  change 2 / s₀ * Real.sqrt (Real.pi / c₀) = _
  dsimp only [s₀, c₀, linearDiniConstant]
  field_simp
  ring

end EllipticLaw.Section4
