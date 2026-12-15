module

public import EllipticLaw.Section5.UnitRadialRealization
public import EllipticLaw.Section5.DiskAnnulusCyclePressure

/-! # The explicit disk-annulus example, including spectral convergence -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem diskAnnulus_padded_profile_eq {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hmp : rMinus < rPlus) (hp : rPlus < 1) (n : ℕ) :
    realizingProfile (diskAnnulusProbabilityMeasure rMinus rPlus) n = fun i j =>
      zeroPaddedProfile (κ := Fin (cyclePadding n))
        (weightedCycleProfile (finRotate (cycleLength n + 1)) (Fin.last (cycleLength n))
          (diskAnnulusCycleWeights ((rMinus / rPlus) ^ 2) (rPlus ^ 2) (cycleLength n)
            (cycleMidpoint (m := cycleWidth n)))) (paddedCycleEquiv n i) (paddedCycleEquiv n j) := by
  funext i j
  change zeroPaddedProfile (κ := Fin (cyclePadding n))
    (realizingCycleProfile (m := cycleWidth n) (diskAnnulusProbabilityMeasure rMinus rPlus)
      (cycleLength n)) (paddedCycleEquiv n i) (paddedCycleEquiv n j) = _
  rw [diskAnnulus_realizing_profile_eq hm hmp hp]

theorem diskAnnulus_ESD_convergence (L : EntryLaw) {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hmp : rMinus < rPlus) (hp : rPlus < 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hLaw : ∀ n, Measure.map (X n) μ = Measure.map
      (randomMatrix (realizingProfile (diskAnnulusProbabilityMeasure rMinus rPlus) n))
      (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    TendstoInMeasure μ (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω))
      (diskAnnulusProbabilityMeasure rMinus rPlus : Measure ℂ)) atTop (fun _ => 0) := by
  have hAdm := diskAnnulus_radial_admissibility hm hmp hp
  exact theorem53_unit_ESD_realization L _ hAdm.1 hAdm.2.1 hAdm.2.2 μ X hX hLaw

theorem diskAnnulus_ESD_almostSure (L : EntryLaw) {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hmp : rMinus < rPlus) (hp : rPlus < 1)
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hLaw : ∀ n, Measure.map (X n) μ = Measure.map
      (randomMatrix (realizingProfile (diskAnnulusProbabilityMeasure rMinus rPlus) n))
      (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop
      (nhds (diskAnnulusProbabilityMeasure rMinus rPlus)) := by
  have hAdm := diskAnnulus_radial_admissibility hm hmp hp
  exact theorem53_unit_ESD_realization_almostSure L _ hAdm.1 hAdm.2.1 hAdm.2.2
    hB hβ hEntry μ X hX hLaw

end EllipticLaw.Section5
