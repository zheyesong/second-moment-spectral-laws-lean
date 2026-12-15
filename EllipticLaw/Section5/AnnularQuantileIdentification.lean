module

public import EllipticLaw.Section5.RadialQuantile
public import EllipticLaw.Section5.DiskAnnulusExample
public import EllipticLaw.Section5.WeightedCycleProfiles

/-! # identification of the example's explicit quantile with the general construction. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem annularGap_general_quantile_eq {α b p : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hp : p ∈ Ioc (0 : ℝ) 1) :
    radialQuantile (squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ)) p =
      annularGapQuantile α b p := by
  let F := squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ)
  let Q := radialQuantile F p
  have hBound := annularGapProbabilityMeasure_ae_norm_le (b := b) hα.le hα1.le
  have hRatio := annularGap_distribution_ratio_antitone hα hα1 hb hb1
  have hC := admissible_squared_cdf_continuousOn (annularGapProbabilityMeasure α b) hRatio
  have hF1 := squared_cdf_one_of_unit_bound (annularGapProbabilityMeasure α b) hBound
  have hMem := radialQuantile_mem hC hF1 hp.2
  have hCand : annularGapQuantile α b p ∈ Icc (0 : ℝ) 1 :=
    ⟨annularGapQuantile_nonneg hα.le hp.1.le, (annularGapQuantile_le hα1.le hp.1.le).trans hp.2⟩
  apply le_antisymm
  · exact radialQuantile_le_of_cdf hCand
      (annularGap_distribution_quantile hα hα1 hb hb1 hp.1.le hp.2).ge
  · change annularGapQuantile α b p ≤ Q
    have hCDF : p ≤ squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ) Q := hMem.2
    by_cases hpb : p ≤ b
    · rw [annularGapQuantile, if_pos hpb]
      by_cases hQi : Q ≤ α * b
      · rw [annularGap_distribution_inner hα hα1 hb hb1 hMem.1.1 hQi] at hCDF
        have hh := (le_div_iff₀ hα).mp hCDF
        simpa only [mul_comm] using hh
      · exact (mul_le_mul_of_nonneg_left hpb hα.le).trans (not_le.mp hQi).le
    · rw [annularGapQuantile, if_neg hpb]
      by_cases hQb : Q ≤ b
      · have hh := (squaredRadiusDistribution_monotone
          (annularGapProbabilityMeasure α b : Measure ℂ)) hQb
        rw [annularGap_distribution_gap hα hα1 hb hb1 (by nlinarith) le_rfl] at hh
        exact False.elim (hpb (hCDF.trans hh))
      · rw [annularGap_distribution_outer hα hα1 hb (not_le.mp hQb).le hMem.1.2] at hCDF
        exact hCDF

theorem annularGap_general_cycle_weights_eq {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    {α b : ℝ} (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (L : ℕ) (p : β → ℝ) (hp : ∀ j, p j ∈ Ioc (0 : ℝ) 1) (j : β) :
    (radialQuantile (squaredRadiusDistribution (annularGapProbabilityMeasure α b : Measure ℂ))
      (p j) / p j) ^ L = diskAnnulusCycleWeights α b L p j := by
  rw [annularGap_general_quantile_eq hα hα1 hb hb1 (hp j)]
  exact (diskAnnulusCycleWeights_eq_quantile L p (fun j => (hp j).1.ne') j).symm

end EllipticLaw.Section5
