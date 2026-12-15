module

public import EllipticLaw.Section5.AnnularGapDistribution

/-! # Compact support, the empty annular region and the radial admissibility condition -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false

theorem annularGapProbabilityMeasure_ae_norm_le {α b : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ᵐ z ∂(annularGapProbabilityMeasure α b : Measure ℂ), ‖z‖ ≤ 1 := by
  change ∀ᵐ z ∂Measure.map (annularGapMap α b) (circularProbabilityMeasure : Measure ℂ), ‖z‖ ≤ 1
  apply (ae_map_iff (annularGapMap_measurable α b).aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)).mpr
  filter_upwards [circularProbabilityMeasure_ae_norm_le] with z hz
  have hh := annularGapMap_norm_sq hα b z
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hb : ‖annularGapMap α b z‖ ^ 2 ≤ 1 := by
    rw [hh]
    split_ifs
    · exact (mul_le_mul_of_nonneg_right hα1 (sq_nonneg ‖z‖)).trans (by simpa using hz2)
    · exact hz2
  nlinarith [norm_nonneg (annularGapMap α b z)]

theorem annularGapProbabilityMeasure_logMoment {α b : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    Integrable (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) (annularGapProbabilityMeasure α b) :=
  compact_log_norm_square_integrable _ (annularGapProbabilityMeasure_ae_norm_le hα hα1)

theorem annularGap_distribution_above_one {α b q : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hq : 1 ≤ q) :
    squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ) q = 1 := by
  have ha : ∀ᵐ z ∂(annularGapProbabilityMeasure α b : Measure ℂ), ‖z‖ ^ 2 ≤ q := by
    filter_upwards [annularGapProbabilityMeasure_ae_norm_le hα hα1] with z hz
    nlinarith [norm_nonneg z]
  unfold squaredRadiusDistribution Measure.real
  rw [(mem_ae_iff_prob_eq_one (measurableSet_le (by fun_prop) measurable_const)).mp ha,
    ENNReal.toReal_one]

theorem annularGap_annulus_mass_zero {α b : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    (annularGapProbabilityMeasure α b : Measure ℂ).real
      {z : ℂ | α * b < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ b} = 0 := by
  have hSub : {z : ℂ | ‖z‖ ^ 2 ≤ α * b} ⊆ {z : ℂ | ‖z‖ ^ 2 ≤ b} := by
    intro z hz
    have hh : α * b ≤ b := by nlinarith
    exact hz.trans hh
  have hSet : {z : ℂ | α * b < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ b} =
      {z : ℂ | ‖z‖ ^ 2 ≤ b} \ {z : ℂ | ‖z‖ ^ 2 ≤ α * b} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_diff, not_le]
    exact and_comm
  rw [hSet, measureReal_sdiff hSub (measurableSet_le (by fun_prop) measurable_const)]
  change squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ) b -
    squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ) (α * b) = 0
  rw [annularGap_distribution_gap hα hα1 hb hb1 (by nlinarith) le_rfl,
    annularGap_distribution_gap hα hα1 hb hb1 le_rfl (by nlinarith), sub_self]

def annularGapRadialRatio (α b q : ℝ) : ℝ :=
  min (1 / q) (max 1 (min (b / q) (1 / α)))

theorem annularGapRadialRatio_antitone {α b : ℝ} (hb : 0 ≤ b) :
    AntitoneOn (annularGapRadialRatio α b) (Set.Ioi 0) := by
  intro p hp q hq hpq
  exact min_le_min (div_le_div_of_nonneg_left zero_le_one hp hpq)
    (max_le_max le_rfl (min_le_min (div_le_div_of_nonneg_left hb hp hpq) le_rfl))

theorem annularGap_distribution_ratio {α b q : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hb1 : b ≤ 1) (hq : 0 < q) :
    squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ) q / q =
      annularGapRadialRatio α b q := by
  have hInv : 1 ≤ 1 / α := (le_div_iff₀ hα).mpr (by linarith)
  unfold annularGapRadialRatio
  by_cases hqb : q ≤ α * b
  · have hq1 : q ≤ 1 := by nlinarith
    have h₁ : 1 / α ≤ b / q := (div_le_div_iff₀ hα hq).mpr (by nlinarith)
    have h₂ : 1 / α ≤ 1 / q := (div_le_div_iff₀ hα hq).mpr (by nlinarith)
    rw [min_eq_right h₁, max_eq_right hInv, min_eq_right h₂,
      annularGap_distribution_inner hα hα1 hb hb1 hq.le hqb]
    field_simp
  · by_cases hqb' : q ≤ b
    · have h₁ : b / q ≤ 1 / α := (div_le_div_iff₀ hq hα).mpr (by nlinarith)
      have h₂ : 1 ≤ b / q := (le_div_iff₀ hq).mpr (by simpa using hqb')
      have h₃ : b / q ≤ 1 / q := div_le_div_of_nonneg_right hb1 hq.le
      rw [min_eq_left h₁, max_eq_right h₂, min_eq_right h₃,
        annularGap_distribution_gap hα hα1 hb hb1 (not_le.mp hqb).le hqb']
    · have h₁ : b / q ≤ 1 := (div_le_one hq).mpr (not_le.mp hqb').le
      have h₂ : min (b / q) (1 / α) ≤ 1 := (min_le_left _ _).trans h₁
      rw [max_eq_left h₂]
      by_cases hq1 : q ≤ 1
      · rw [min_eq_right ((le_div_iff₀ hq).mpr (by simpa using hq1)),
          annularGap_distribution_outer hα hα1 hb (not_le.mp hqb').le hq1, div_self hq.ne']
      · rw [min_eq_left ((div_le_one hq).mpr (not_le.mp hq1).le),
          annularGap_distribution_above_one hα.le hα1.le (not_le.mp hq1).le]

theorem annularGap_distribution_ratio_antitone {α b : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    AntitoneOn (fun q => squaredRadiusDistribution
      (annularGapProbabilityMeasure α b : Measure ℂ) q / q) (Set.Ioi 0) := by
  intro p hp q hq hpq
  change squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ) q / q ≤
    squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ) p / p
  rw [annularGap_distribution_ratio hα hα1 hb hb1 hp,
    annularGap_distribution_ratio hα hα1 hb hb1 hq]
  exact annularGapRadialRatio_antitone hb.le hp hq hpq

end EllipticLaw.Section5
