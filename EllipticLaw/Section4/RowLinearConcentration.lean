module

public import EllipticLaw.Section4.LargeCoefficientRowConcentration

/-! # The dimension-uniform linear-form bound in Lemma 2.2 -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def rowLinearLaw {ι : Type*} [Fintype ι] (L : CenteredUnitLaw) (b : ι → ℂ) : Measure ℂ :=
  (rowMeasure L ι).map (rowLinearForm b)

instance rowLinearLaw_probability {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) (b : ι → ℂ) : IsProbabilityMeasure (rowLinearLaw L b) :=
  (Measure.isProbabilityMeasure_map_iff (rowLinearForm_measurable b).aemeasurable).mpr inferInstance

theorem rowLinear_probability_bound {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) {r₀ : ℝ} (hr₀ : 0 < r₀) (hQ : concentrationFunction L.law r₀ ≤ 1 / 2)
    (b : ι → ℂ) (hb : ∑ j, ‖b j‖ ^ 2 = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (w : ℂ) :
    (rowMeasure L ι).real {x | ‖rowLinearForm b x - w‖ ≤ r} ≤
      concentrationFunction L.law (Real.sqrt r) + linearDiniConstant r₀ * Real.sqrt r := by
  classical
  by_cases hlarge : ∃ j, Real.sqrt r ≤ ‖b j‖
  · obtain ⟨j, hj⟩ := hlarge
    exact (largeCoefficient_row_concentration L b hr j hj w).trans
      (le_add_of_nonneg_right (mul_nonneg (linearDiniConstant_nonneg r₀) (Real.sqrt_nonneg r)))
  · have hsmall (j : ι) : ‖b j‖ ≤ Real.sqrt r := le_of_lt (lt_of_not_ge (fun h => hlarge ⟨j, h⟩))
    exact (smallCoefficient_row_concentration L hr₀ hQ b hb hr hr1 hsmall w).trans
      (le_add_of_nonneg_left (concentrationFunction_nonneg L.law _))

theorem rowLinear_concentration_bound {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) {r₀ : ℝ} (hr₀ : 0 < r₀) (hQ : concentrationFunction L.law r₀ ≤ 1 / 2)
    (b : ι → ℂ) (hb : ∑ j, ‖b j‖ ^ 2 = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    concentrationFunction (rowLinearLaw L b) r ≤
      concentrationFunction L.law (Real.sqrt r) + linearDiniConstant r₀ * Real.sqrt r := by
  apply ciSup_le
  intro w
  change (rowLinearLaw L b).real {z | ‖z - w‖ ≤ r} ≤ _
  rw [rowLinearLaw, map_measureReal_apply (rowLinearForm_measurable b) (by measurability)]
  exact rowLinear_probability_bound L hr₀ hQ b hb hr hr1 w

end EllipticLaw.Section4
