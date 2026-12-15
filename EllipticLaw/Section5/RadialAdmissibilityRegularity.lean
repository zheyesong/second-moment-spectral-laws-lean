module

public import EllipticLaw.Section5.AnnularGapSupport
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Positive-radius regularity forced by the condition F(q)/q decreasing -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem radial_cdf_increment_bound {F : ℝ → ℝ}
    (hF : ∀ q, F q ≤ 1)
    (hRatio : AntitoneOn (fun q => F q / q) (Set.Ioi 0))
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : F q - F p ≤ (q - p) / p := by
  have hq := hp.trans_le hpq
  have hh := hRatio hp hq hpq
  change F q / q ≤ F p / p at hh
  have hm := (div_le_div_iff₀ hq hp).mp hh
  apply (le_div_iff₀ hp).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr (hF p)) (sub_nonneg.mpr hpq)]

theorem radial_cdf_lipschitz_away_zero {F : ℝ → ℝ}
    (hMono : Monotone F) (hF : ∀ q, F q ≤ 1)
    (hRatio : AntitoneOn (fun q => F q / q) (Set.Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith ⟨1 / δ, by positivity⟩ F (Set.Ici δ) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  change δ ≤ p at hp
  change δ ≤ q at hq
  change |F p - F q| ≤ (1 / δ) * |p - q|
  rcases le_total p q with hpq | hqp
  · rw [abs_of_nonpos (sub_nonpos.mpr (hMono hpq)), abs_of_nonpos (sub_nonpos.mpr hpq)]
    have hh := radial_cdf_increment_bound hF hRatio (hδ.trans_le hp) hpq
    have hd := div_le_div_of_nonneg_left (sub_nonneg.mpr hpq) hδ hp
    calc
      -(F p - F q) = F q - F p := by ring
      _ ≤ (q - p) / δ := hh.trans hd
      _ = 1 / δ * -(p - q) := by ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (hMono hqp)), abs_of_nonneg (sub_nonneg.mpr hqp)]
    have hh := radial_cdf_increment_bound hF hRatio (hδ.trans_le hq) hqp
    have hd := div_le_div_of_nonneg_left (sub_nonneg.mpr hqp) hδ hq
    exact (hh.trans hd).trans_eq (by ring)

theorem radial_cdf_continuousAt_positive {F : ℝ → ℝ}
    (hMono : Monotone F) (hF : ∀ q, F q ≤ 1)
    (hRatio : AntitoneOn (fun q => F q / q) (Set.Ioi 0))
    {q : ℝ} (hq : 0 < q) : ContinuousAt F q := by
  have hl := radial_cdf_lipschitz_away_zero hMono hF hRatio (half_pos hq)
  exact hl.continuousOn.continuousAt (Ici_mem_nhds (by linarith : q / 2 < q))

theorem squaredRadiusDistribution_le_one (ν : ProbabilityMeasure ℂ) (q : ℝ) :
    squaredRadiusDistribution (ν : Measure ℂ) q ≤ 1 := by
  exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)

theorem radial_admissibility_cdf_continuous (ν : ProbabilityMeasure ℂ)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Set.Ioi 0))
    {q : ℝ} (hq : 0 < q) : ContinuousAt (squaredRadiusDistribution (ν : Measure ℂ)) q :=
  radial_cdf_continuousAt_positive (squaredRadiusDistribution_monotone _)
    (squaredRadiusDistribution_le_one ν) hRatio hq

end EllipticLaw.Section5
