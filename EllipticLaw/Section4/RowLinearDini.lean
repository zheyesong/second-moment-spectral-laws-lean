module

public import EllipticLaw.Section4.RowLinearConcentration
public import EllipticLaw.Section4.SquareRootDiniSubstitution
public import EllipticLaw.Section4.DiniNonconcentration

/-! # The uniform Dini bound for normalized independent linear forms -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem sqrt_concentration_integrand_intervalIntegrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hD : HasDiniSmallBall μ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IntervalIntegrable (fun r => concentrationFunction μ (Real.sqrt r) / r) volume 0 δ := by
  apply sqrt_dini_intervalIntegrable _ hδ
  apply (dini_integrand_intervalIntegrable μ hD).mono_set
  rw [Set.uIcc_of_le (Real.sqrt_nonneg δ), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact Set.Icc_subset_Icc le_rfl (Real.sqrt_le_one.mpr hδ1)

theorem rowLinear_dini_integrand_intervalIntegrable {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) (hD : HasDiniSmallBall L.law)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hQ : concentrationFunction L.law r₀ ≤ 1 / 2)
    (b : ι → ℂ) (hb : ∑ j, ‖b j‖ ^ 2 = 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IntervalIntegrable (fun r => concentrationFunction (rowLinearLaw L b) r / r) volume 0 δ := by
  have hE := (sqrt_concentration_integrand_intervalIntegrable L.law hD hδ hδ1).add
    ((sqrt_div_intervalIntegrable hδ).const_mul (linearDiniConstant r₀))
  have hm : Measurable (fun r => concentrationFunction (rowLinearLaw L b) r / r) :=
    (concentrationFunction_measurable _).div measurable_id
  apply hE.mono_fun' hm.aestronglyMeasurable
  rw [Set.uIoc_of_le hδ]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (div_nonneg (concentrationFunction_nonneg _ _) hr.1.le)]
  have hh := div_le_div_of_nonneg_right
    (rowLinear_concentration_bound L hr₀ hQ b hb hr.1 (hr.2.trans hδ1)) hr.1.le
  simpa only [add_div, mul_div_assoc, Pi.add_apply] using hh

theorem rowLinear_hasDiniSmallBall {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) (hD : HasDiniSmallBall L.law)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hQ : concentrationFunction L.law r₀ ≤ 1 / 2)
    (b : ι → ℂ) (hb : ∑ j, ‖b j‖ ^ 2 = 1) : HasDiniSmallBall (rowLinearLaw L b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    (rowLinear_dini_integrand_intervalIntegrable L hD hr₀ hQ b hb (by norm_num) le_rfl)

theorem rowLinear_diniEnvelope_bound {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) (hD : HasDiniSmallBall L.law)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hQ : concentrationFunction L.law r₀ ≤ 1 / 2)
    (b : ι → ℂ) (hb : ∑ j, ‖b j‖ ^ 2 = 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    diniEnvelope (rowLinearLaw L b) δ ≤
      2 * diniEnvelope L.law (Real.sqrt δ) + 2 * linearDiniConstant r₀ * Real.sqrt δ := by
  have h₁ := sqrt_concentration_integrand_intervalIntegrable L.law hD hδ hδ1
  have h₂ := (sqrt_div_intervalIntegrable hδ).const_mul (linearDiniConstant r₀)
  have hrow := rowLinear_dini_integrand_intervalIntegrable L hD hr₀ hQ b hb hδ hδ1
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo hδ hrow (h₁.add h₂) (fun r hr => by
    have hbnd := div_le_div_of_nonneg_right
      (rowLinear_concentration_bound L hr₀ hQ b hb hr.1 (hr.2.le.trans hδ1)) hr.1.le
    simpa only [add_div, mul_div_assoc, Pi.add_apply] using hbnd)
  change diniEnvelope (rowLinearLaw L b) δ ≤ _ at hh
  refine hh.trans_eq ?_
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    sqrt_dini_substitution _ hδ, integral_sqrt_div hδ]
  change 2 * diniEnvelope L.law (Real.sqrt δ) + linearDiniConstant r₀ * (2 * Real.sqrt δ) = _
  ring

theorem EntryLaw.normalized_linear_forms_dini (L : EntryLaw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] (b : ι → ℂ), (∑ j, ‖b j‖ ^ 2 = 1) →
      HasDiniSmallBall (rowLinearLaw L.toCenteredUnitLaw b) ∧
        ∀ δ ∈ Set.Icc (0 : ℝ) 1,
          diniEnvelope (rowLinearLaw L.toCenteredUnitLaw b) δ ≤
            2 * diniEnvelope L.law (Real.sqrt δ) + 2 * C * Real.sqrt δ := by
  obtain ⟨r₀, hr₀, _, hQ⟩ := exists_dini_nonconcentration_scale L.law L.dini
  refine ⟨linearDiniConstant r₀, linearDiniConstant_nonneg r₀, ?_⟩
  intro ι _ b hb
  exact ⟨rowLinear_hasDiniSmallBall L.toCenteredUnitLaw L.dini hr₀ hQ b hb,
    fun δ hδ => rowLinear_diniEnvelope_bound L.toCenteredUnitLaw L.dini hr₀ hQ b hb hδ.1 hδ.2⟩

end EllipticLaw.Section4
