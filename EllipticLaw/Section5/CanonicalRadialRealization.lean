module

public import EllipticLaw.Section5.RadialRealization
public import EllipticLaw.Section5.DiskAnnulusRealization
public import Mathlib.Probability.ProductMeasure

/-! # A literal countable-product realization of the constructed random matrices -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev EntrySequenceSample := (n : ℕ) → Section4.SampleSpace (Fin (n + 1))

def entrySequenceMeasure (L : CenteredUnitLaw) : Measure EntrySequenceSample :=
  Measure.infinitePi (fun n => Section4.sampleMeasure L (Fin (n + 1)))

instance entrySequenceMeasure_probability (L : CenteredUnitLaw) :
    IsProbabilityMeasure (entrySequenceMeasure L) := by unfold entrySequenceMeasure; infer_instance

def sampledProfileSequence (S : GeneralProfileSequence) (n : ℕ) (x : EntrySequenceSample) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := randomMatrix (S.S n) (x n)

theorem sampledProfileSequence_measurable (S : GeneralProfileSequence) (n : ℕ) :
    Measurable (sampledProfileSequence S n) :=
  (randomMatrix_continuous (S.S n)).measurable.comp (measurable_pi_apply n)

theorem sampledProfileSequence_map (L : CenteredUnitLaw) (S : GeneralProfileSequence) (n : ℕ) :
    Measure.map (sampledProfileSequence S n) (entrySequenceMeasure L) =
      Measure.map (randomMatrix (S.S n)) (Section4.sampleMeasure L (Fin (n + 1))) := by
  change Measure.map ((randomMatrix (S.S n)) ∘ Function.eval n)
    (Measure.infinitePi (fun k => Section4.sampleMeasure L (Fin (k + 1)))) = _
  rw [← Measure.map_map (randomMatrix_continuous (S.S n)).measurable (measurable_pi_apply n),
    Measure.infinitePi_map_eval]

theorem theorem53_canonical_ESD_realization (L : EntryLaw) (ν : ProbabilityMeasure ℂ)
    {M : ℝ} (hM : 0 < M) (hRot : RotationInvariant (ν : Measure ℂ))
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    let S := boundedRealizingProfileSequence ν hM hBound hRatio
    TendstoInMeasure (entrySequenceMeasure L.toCenteredUnitLaw)
      (fun n x => boundedLipschitzDist (empiricalEigenvalueMeasure (sampledProfileSequence S n x))
        (ν : Measure ℂ)) atTop (fun _ => 0) := by
  exact theorem53_ESD_realization L ν hM hRot hBound hRatio
    (entrySequenceMeasure L.toCenteredUnitLaw) _ (sampledProfileSequence_measurable _)
    (sampledProfileSequence_map L.toCenteredUnitLaw _)

theorem diskAnnulus_canonical_ESD_convergence (L : EntryLaw) {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hmp : rMinus < rPlus) (hp : rPlus < 1) :
    let ν := diskAnnulusProbabilityMeasure rMinus rPlus
    let hAdm := diskAnnulus_radial_admissibility hm hmp hp
    let S := realizingProfileSequence ν hAdm.2.1 hAdm.2.2
    TendstoInMeasure (entrySequenceMeasure L.toCenteredUnitLaw)
      (fun n x => boundedLipschitzDist (empiricalEigenvalueMeasure (sampledProfileSequence S n x))
        (ν : Measure ℂ)) atTop (fun _ => 0) := by
  exact diskAnnulus_ESD_convergence L hm hmp hp (entrySequenceMeasure L.toCenteredUnitLaw) _
    (sampledProfileSequence_measurable _) (sampledProfileSequence_map L.toCenteredUnitLaw _)

end EllipticLaw.Section5
