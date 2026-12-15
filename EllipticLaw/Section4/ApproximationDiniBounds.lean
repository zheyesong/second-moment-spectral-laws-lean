module

public import EllipticLaw.Section4.BoundedDensityDini
public import EllipticLaw.Section4.ScaledDiniSubstitution
public import EllipticLaw.Section4.DiniAtomless

/-! # A common Dini envelope and nonconcentration scale for the approximants -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem diniEnvelope_dilation_bound (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hDμ : HasDiniSmallBall μ) (hDν : HasDiniSmallBall ν) {K c δ : ℝ}
    (hc : 0 < c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hcδ1 : c * δ ≤ 1)
    (hQ : ∀ r : ℝ, 0 < r → concentrationFunction ν r ≤ K * concentrationFunction μ (c * r)) :
    diniEnvelope ν δ ≤ K * diniEnvelope μ (c * δ) := by
  have hν := (dini_integrand_intervalIntegrable ν hDν).mono_set (by
    rw [Set.uIcc_of_le hδ, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc le_rfl hδ1)
  have hμ := (dini_integrand_intervalIntegrable μ hDμ).mono_set (by
    rw [Set.uIcc_of_le (mul_nonneg hc.le hδ), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc le_rfl hcδ1)
  have hscaled := scaled_dini_intervalIntegrable (concentrationFunction μ) hc δ hμ
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo hδ hν (hscaled.const_mul K) (fun r hr => by
    have hb := div_le_div_of_nonneg_right (hQ r hr.1) hr.1.le
    simpa only [mul_div_assoc] using hb)
  change diniEnvelope ν δ ≤ _ at hh
  refine hh.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, scaled_dini_substitution _ hc]
  rfl

theorem EntryLaw.approximation_diniEnvelope_bound (L : EntryLaw) :
    ∀ᶠ m in atTop, ∀ δ ∈ Set.Icc (0 : ℝ) (1 / 4),
      diniEnvelope (boundedEntryApproximation L.toCenteredUnitLaw m).law δ ≤ 2 * diniEnvelope L.law (4 * δ) := by
  filter_upwards [boundedEntryApproximation_eventually_concentration L.toCenteredUnitLaw] with m hm
  intro δ hδ
  exact diniEnvelope_dilation_bound L.law _ L.dini (boundedEntryApproximation_dini L.toCenteredUnitLaw m)
    (by norm_num : (0 : ℝ) < 4) hδ.1 (by linarith [hδ.2]) (by linarith [hδ.2])
    (fun r hr => hm r hr.le)

theorem EntryLaw.exists_approximation_nonconcentration_scale (L : EntryLaw) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ concentrationFunction L.law r₀ ≤ 1 / 2 ∧
      ∀ᶠ m in atTop, concentrationFunction (boundedEntryApproximation L.toCenteredUnitLaw m).law r₀ ≤ 1 / 2 := by
  obtain ⟨r, hr, hr1, hQ⟩ := dini_concentration_arbitrarily_small L.law L.dini (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨r / 4, by positivity, by linarith, ?_, ?_⟩
  · have hh := concentrationFunction_monotone L.law (by linarith : r / 4 ≤ r)
    linarith
  · filter_upwards [boundedEntryApproximation_eventually_concentration L.toCenteredUnitLaw] with m hm
    have hh := hm (r / 4) (by positivity)
    rw [show 4 * (r / 4) = r by ring] at hh
    linarith

end EllipticLaw.Section4
