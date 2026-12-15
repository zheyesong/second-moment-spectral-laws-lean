module

public import EllipticLaw.Section5.AnnularGapRadialMap

/-! # The exact disk-annulus squared-radius distribution and its quantile -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false

theorem annularGap_distribution_inner {α b q : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hq : 0 ≤ q) (hqb : q ≤ α * b) :
    squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ) q = q / α := by
  unfold squaredRadiusDistribution
  change (Measure.map (annularGapMap α b) (circularProbabilityMeasure : Measure ℂ)).real _ = _
  rw [map_measureReal_apply (annularGapMap_measurable α b)
    (measurableSet_le (by fun_prop) measurable_const),
    annularGapMap_sublevel_inner hα hα1 hb hq hqb]
  apply circular_squaredRadiusDistribution (div_nonneg hq hα.le)
  exact (div_le_iff₀ hα).mpr (by nlinarith)

theorem annularGap_distribution_gap {α b q : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hq : α * b ≤ q) (hqb : q ≤ b) :
    squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ) q = b := by
  unfold squaredRadiusDistribution
  change (Measure.map (annularGapMap α b) (circularProbabilityMeasure : Measure ℂ)).real _ = _
  rw [map_measureReal_apply (annularGapMap_measurable α b)
    (measurableSet_le (by fun_prop) measurable_const),
    annularGapMap_sublevel_gap hα hα1 hb hq hqb]
  exact circular_squaredRadiusDistribution hb.le hb1

theorem annularGap_distribution_outer {α b q : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hq : b ≤ q) (hq1 : q ≤ 1) :
    squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ) q = q := by
  unfold squaredRadiusDistribution
  change (Measure.map (annularGapMap α b) (circularProbabilityMeasure : Measure ℂ)).real _ = _
  rw [map_measureReal_apply (annularGapMap_measurable α b)
    (measurableSet_le (by fun_prop) measurable_const),
    annularGapMap_sublevel_outer hα hα1 hb hq]
  exact circular_squaredRadiusDistribution (hb.le.trans hq) hq1

def annularGapCDF (α b q : ℝ) : ℝ :=
  if q ≤ α * b then q / α else if q ≤ b then b else q

theorem annularGap_distribution_formula {α b q : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ) q =
      annularGapCDF α b q := by
  unfold annularGapCDF
  split_ifs with h₁ h₂
  · exact annularGap_distribution_inner hα hα1 hb hb1 hq h₁
  · exact annularGap_distribution_gap hα hα1 hb hb1 (not_le.mp h₁).le h₂
  · exact annularGap_distribution_outer hα hα1 hb (not_le.mp h₂).le hq1

theorem annularGap_no_atom_zero {α b : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    (annularGapProbabilityMeasure α b : Measure ℂ).real {0} = 0 := by
  rw [← squaredRadiusDistribution_zero,
    annularGap_distribution_inner hα hα1 hb hb1 le_rfl (mul_pos hα hb).le, zero_div]

def annularGapQuantile (α b p : ℝ) : ℝ := if p ≤ b then α * p else p

theorem annularGapQuantile_nonneg {α b p : ℝ} (hα : 0 ≤ α) (hp : 0 ≤ p) :
    0 ≤ annularGapQuantile α b p := by
  unfold annularGapQuantile
  split_ifs <;> positivity

theorem annularGapQuantile_le {α b p : ℝ} (hα : α ≤ 1) (hp : 0 ≤ p) :
    annularGapQuantile α b p ≤ p := by
  unfold annularGapQuantile
  split_ifs
  · nlinarith
  · exact le_rfl

theorem annularGapQuantile_ratio_monotone {α b : ℝ} (hα : α ≤ 1) :
    MonotoneOn (fun p => annularGapQuantile α b p / p) (Set.Ioi 0) := by
  intro p hp q hq hpq
  change 0 < p at hp
  change 0 < q at hq
  by_cases hpb : p ≤ b <;> by_cases hqb : q ≤ b
  · simp only [annularGapQuantile, if_pos hpb, if_pos hqb, mul_div_cancel_right₀ _ hp.ne',
      mul_div_cancel_right₀ _ hq.ne', le_refl]
  · simpa only [annularGapQuantile, if_pos hpb, if_neg hqb,
      mul_div_cancel_right₀ _ hp.ne', div_self hq.ne'] using hα
  · exact False.elim (hpb (hpq.trans hqb))
  · simp only [annularGapQuantile, if_neg hpb, if_neg hqb, div_self hp.ne', div_self hq.ne', le_refl]

theorem annularGap_distribution_quantile {α b p : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ)
      (annularGapQuantile α b p) = p := by
  by_cases hpb : p ≤ b
  · rw [annularGapQuantile, if_pos hpb,
      annularGap_distribution_inner hα hα1 hb hb1 (mul_nonneg hα.le hp)
        (mul_le_mul_of_nonneg_left hpb hα.le)]
    exact mul_div_cancel_left₀ p hα.ne'
  · rw [annularGapQuantile, if_neg hpb]
    exact annularGap_distribution_outer hα hα1 hb (not_le.mp hpb).le hp1

end EllipticLaw.Section5
