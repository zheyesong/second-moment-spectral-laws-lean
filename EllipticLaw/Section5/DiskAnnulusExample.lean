module

public import EllipticLaw.Section5.AnnularGapDensity

/-! # The disk separated from an annulus in the paper's radius parameters -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false

def diskAnnulusProbabilityMeasure (rMinus rPlus : ℝ) : ProbabilityMeasure ℂ :=
  annularGapProbabilityMeasure ((rMinus / rPlus) ^ 2) (rPlus ^ 2)

theorem diskAnnulus_parameters {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hmp : rMinus < rPlus) (hp : rPlus < 1) :
    0 < (rMinus / rPlus) ^ 2 ∧ (rMinus / rPlus) ^ 2 < 1 ∧
      0 < rPlus ^ 2 ∧ rPlus ^ 2 < 1 ∧
      (rMinus / rPlus) ^ 2 * rPlus ^ 2 = rMinus ^ 2 := by
  have hp0 := hm.trans hmp
  have hd0 := div_pos hm hp0
  have hd1 : rMinus / rPlus < 1 := (div_lt_one hp0).mpr hmp
  refine ⟨sq_pos_of_pos hd0, by nlinarith, sq_pos_of_pos hp0, by nlinarith, ?_⟩
  field_simp

theorem diskAnnulus_area_density {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hmp : rMinus < rPlus) (hp : rPlus < 1) :
    (diskAnnulusProbabilityMeasure rMinus rPlus : Measure ℂ) =
      ENNReal.ofReal (1 / (Real.pi * (rMinus / rPlus) ^ 2)) •
        (volume : Measure ℂ).restrict {z : ℂ | ‖z‖ < rMinus} +
      ENNReal.ofReal (1 / Real.pi) •
        (volume : Measure ℂ).restrict {z : ℂ | rPlus < ‖z‖ ∧ ‖z‖ < 1} := by
  obtain ⟨hα, hα1, hb, hb1, he⟩ := diskAnnulus_parameters hm hmp hp
  rw [diskAnnulusProbabilityMeasure, annularGapProbabilityMeasure_density hα hb1, he]
  have hInner : (volume : Measure ℂ).restrict {z : ℂ | ‖z‖ ^ 2 ≤ rMinus ^ 2} =
      (volume : Measure ℂ).restrict {z : ℂ | ‖z‖ < rMinus} := by
    apply Measure.restrict_congr_set
    have hs : (volume : Measure ℂ) (Metric.sphere (0 : ℂ) rMinus) = 0 :=
      Measure.addHaar_sphere volume 0 rMinus
    filter_upwards [compl_mem_ae_iff.mpr hs] with z hz
    have hn : ‖z‖ ≠ rMinus := by simpa only [Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right] using hz
    change (‖z‖ ^ 2 ≤ rMinus ^ 2) = (‖z‖ < rMinus)
    apply propext
    constructor
    · intro hh
      have hle : ‖z‖ ≤ rMinus := by nlinarith [norm_nonneg z]
      exact lt_of_le_of_ne hle hn
    · intro hh
      nlinarith [norm_nonneg z]
  have hOuter : {z : ℂ | rPlus ^ 2 < ‖z‖ ^ 2 ∧ ‖z‖ < 1} =
      {z : ℂ | rPlus < ‖z‖ ∧ ‖z‖ < 1} := by
    ext z
    simp only [Set.mem_setOf_eq]
    have heq : rPlus ^ 2 < ‖z‖ ^ 2 ↔ rPlus < ‖z‖ := by
      constructor <;> intro hh <;> nlinarith [norm_nonneg z, hm.trans hmp]
    rw [heq]
  rw [hInner, hOuter]

theorem diskAnnulus_radial_distribution_gap {rMinus rPlus q : ℝ}
    (hm : 0 < rMinus) (hmp : rMinus < rPlus) (hp : rPlus < 1)
    (hqm : rMinus ^ 2 ≤ q) (hqp : q ≤ rPlus ^ 2) :
    squaredRadiusDistribution (diskAnnulusProbabilityMeasure rMinus rPlus : Measure ℂ) q = rPlus ^ 2 := by
  obtain ⟨hα, hα1, hb, hb1, he⟩ := diskAnnulus_parameters hm hmp hp
  exact annularGap_distribution_gap hα hα1 hb hb1.le (by rwa [he]) hqp

theorem diskAnnulus_no_atom_zero {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hmp : rMinus < rPlus) (hp : rPlus < 1) :
    (diskAnnulusProbabilityMeasure rMinus rPlus : Measure ℂ).real {0} = 0 := by
  obtain ⟨hα, hα1, hb, hb1, he⟩ := diskAnnulus_parameters hm hmp hp
  exact annularGap_no_atom_zero hα hα1 hb hb1.le

theorem diskAnnulus_radial_admissibility {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hmp : rMinus < rPlus) (hp : rPlus < 1) :
    RotationInvariant (diskAnnulusProbabilityMeasure rMinus rPlus : Measure ℂ) ∧
      (∀ᵐ z ∂(diskAnnulusProbabilityMeasure rMinus rPlus : Measure ℂ), ‖z‖ ≤ 1) ∧
      AntitoneOn (fun q => squaredRadiusDistribution
        (diskAnnulusProbabilityMeasure rMinus rPlus : Measure ℂ) q / q) (Set.Ioi 0) := by
  obtain ⟨hα, hα1, hb, hb1, he⟩ := diskAnnulus_parameters hm hmp hp
  exact ⟨annularGapProbabilityMeasure_rotationInvariant _ _,
    annularGapProbabilityMeasure_ae_norm_le hα.le hα1.le,
    annularGap_distribution_ratio_antitone hα hα1 hb hb1.le⟩

end EllipticLaw.Section5
