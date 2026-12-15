module

public import EllipticLaw.Section4.UniformPressureTails

/-! # A disk-average potential bound on radial tail probabilities -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def diskLogBaseline (R : ℝ) : ℝ := Real.log R - 1 / 2

theorem diskLogPotential_eq_log_of_norm_ge {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : R ≤ ‖w‖) :
    diskLogPotential R w = Real.log ‖w‖ := by
  rw [diskLogPotential_formula hR]
  by_cases h : ‖w‖ ≤ R
  · rw [if_pos h, le_antisymm h hw]
    field_simp <;> ring
  · rw [if_neg h]

theorem diskLogPotential_indicator_lower {R : ℝ} (hR : 0 < R) (w : ℂ) :
    diskLogBaseline R + (1 / 2 : ℝ) * (if R ≤ ‖w‖ then 1 else 0) ≤ diskLogPotential R w := by
  by_cases hw : R ≤ ‖w‖
  · rw [if_pos hw, diskLogPotential_eq_log_of_norm_ge hR hw]
    have hh := Real.log_le_log hR hw
    dsimp [diskLogBaseline]
    linarith
  · rw [if_neg hw, diskLogPotential_formula hR w, if_pos (le_of_not_ge hw)]
    dsimp [diskLogBaseline]
    have hh : 0 ≤ ‖w‖ ^ 2 / (2 * R ^ 2) := by positivity
    linarith

theorem norm_tail_le_disk_potential_excess (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B) {R : ℝ} (hR : 0 < R) :
    ν.real {w : ℂ | R ≤ ‖w‖} ≤ 2 * (diskAverage R (measureLogPotential ν) 0 - diskLogBaseline R) := by
  let A := {w : ℂ | R ≤ ‖w‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_norm
  have hi : Integrable (diskLogPotential R) ν := by
    simpa only [sub_zero] using! compact_measure_diskLogPotential_integrable ν hB 0 R
  have hInd : Integrable (A.indicator (fun _ => (1 : ℝ))) ν := (integrable_const (1 : ℝ)).indicator hA
  have hLower : Integrable (fun w => diskLogBaseline R + (1 / 2 : ℝ) * A.indicator (fun _ => (1 : ℝ)) w) ν :=
    (integrable_const _).add (hInd.const_mul _)
  have hh := integral_mono hLower hi (diskLogPotential_indicator_lower hR)
  have hMass : (∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂ν) = ν.real A := by
    rw [integral_indicator hA, integral_const, smul_eq_mul, mul_one]
    simp only [Measure.real, Measure.restrict_apply_univ]
  rw [integral_add (integrable_const _) (hInd.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hMass] at hh
  have hAverage := diskAverage_measureLogPotential ν hB 0 R
  simp only [sub_zero] at hAverage
  change ν.real A ≤ _
  linarith

theorem cutoffDeficit_le_norm_tail (ν : Measure ℂ) [IsProbabilityMeasure ν] (R : ℝ) :
    cutoffDeficit ν R ≤ ν.real {w : ℂ | R ≤ ‖w‖} := by
  let A := {w : ℂ | R ≤ ‖w‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_norm
  have hχ := compactDiskCutoff_integrable ν R
  have hInd : Integrable (A.indicator (fun _ => (1 : ℝ))) ν := (integrable_const (1 : ℝ)).indicator hA
  have hh := integral_mono ((integrable_const (1 : ℝ)).sub hχ) hInd (fun w => by
    change 1 - compactDiskCutoff R w ≤ A.indicator (fun _ => (1 : ℝ)) w
    by_cases hw : R ≤ ‖w‖
    · rw [Set.indicator_of_mem (show w ∈ A from hw)]
      linarith [compactDiskCutoff_nonneg R w]
    · rw [Set.indicator_of_notMem (show w ∉ A from hw), compactDiskCutoff_eq_one (le_of_not_ge hw)]
      norm_num)
  change (∫ w, (1 - compactDiskCutoff R w) ∂ν) ≤ ∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂ν at hh
  rw [integral_sub (integrable_const _) hχ, integral_const, probReal_univ, one_smul,
    integral_indicator hA, integral_const, smul_eq_mul, mul_one] at hh
  simpa only [cutoffDeficit, Measure.real, Measure.restrict_apply_univ] using! hh

theorem cutoffDeficit_le_disk_potential_excess (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B) {R : ℝ} (hR : 0 < R) :
    cutoffDeficit ν R ≤ 2 * (diskAverage R (measureLogPotential ν) 0 - diskLogBaseline R) :=
  (cutoffDeficit_le_norm_tail ν R).trans (norm_tail_le_disk_potential_excess ν hB hR)

end EllipticLaw.Section4
