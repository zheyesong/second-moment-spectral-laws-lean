module

public import EllipticLaw.Section4.ComplexConditionalTruncation
public import EllipticLaw.Appendix.UniformCharacteristicGap

/-! # Uniformly positive truncation masses from the unit second moment -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem CenteredUnitLaw.norm_tail_secondMoment (L : CenteredUnitLaw) {R : ℝ} (hR : 0 < R) :
    L.law.real {z : ℂ | R < ‖z‖} ≤ 1 / R ^ 2 := by
  let ν := L.law.map (fun z : ℂ => ‖z‖)
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hi : Integrable (fun t : ℝ => t ^ 2) ν :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).mpr L.square_integrable
  have hh := scalar_abs_tail_secondMoment_bound ν hi hR
  have hM : (∫ t : ℝ, t ^ 2 ∂ν) = 1 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    exact L.variance
  rw [hM, map_measureReal_apply (by fun_prop) (show MeasurableSet {t : ℝ | R < |t|} by measurability)] at hh
  have he : (fun z : ℂ => ‖z‖) ⁻¹' {t : ℝ | R < |t|} = {z : ℂ | R < ‖z‖} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_of_nonneg (norm_nonneg z)]
  rw [he] at hh
  exact hh

theorem CenteredUnitLaw.truncation_mass_three_quarters (L : CenteredUnitLaw) (m : ℕ) :
    3 / 4 ≤ L.law.real (entryTruncationSet (m + 2)) := by
  have hR : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by norm_num
  have ht := L.norm_tail_secondMoment (R := ((m + 2 : ℕ) : ℝ)) (by linarith)
  have he : {z : ℂ | ((m + 2 : ℕ) : ℝ) < ‖z‖} = (entryTruncationSet (m + 2))ᶜ := by
    ext z
    simp only [entryTruncationSet, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [he, measureReal_compl (entryTruncationSet_measurable _), probReal_univ] at ht
  have hdiv : 1 / (((m + 2 : ℕ) : ℝ) ^ 2) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < (((m + 2 : ℕ) : ℝ) ^ 2))).mpr
    nlinarith
  linarith

theorem CenteredUnitLaw.truncation_mass_ne_zero (L : CenteredUnitLaw) (m : ℕ) :
    L.law (entryTruncationSet (m + 2)) ≠ 0 := by
  intro hz
  have hh := L.truncation_mass_three_quarters m
  simp only [Measure.real_def, hz, ENNReal.toReal_zero] at hh
  norm_num at hh

end EllipticLaw.Section4
