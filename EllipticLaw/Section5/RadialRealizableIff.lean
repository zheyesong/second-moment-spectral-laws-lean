module

public import EllipticLaw.Section5.CanonicalRadialRealization
public import EllipticLaw.Section5.ESDRadialNecessity

/-! # The full if-and-only-if characterization in Theorem 5.3 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def RealizableRadialLimit (L : EntryLaw) (M : ℝ) (ν : ProbabilityMeasure ℂ) : Prop :=
  ∃ S : GeneralProfileSequence, VanishingMaxEntry S ∧
    (∀ n i, (∑ j, S.S n i j) ≤ M) ∧ (∀ n j, (∑ i, S.S n i j) ≤ M) ∧
    TendstoInMeasure (entrySequenceMeasure L.toCenteredUnitLaw)
      (fun n x => boundedLipschitzDist (empiricalEigenvalueMeasure (sampledProfileSequence S n x))
        (ν : Measure ℂ)) atTop (fun _ => 0)

theorem theorem53_realizable_iff (L : EntryLaw) {M : ℝ} (hM : 0 < M) (ν : ProbabilityMeasure ℂ) :
    RealizableRadialLimit L M ν ↔
      RotationInvariant (ν : Measure ℂ) ∧
        (∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M) ∧
        AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0) := by
  constructor
  · rintro ⟨S, hDiff, hRows, _, hLimit⟩
    exact theorem53_ESD_subsequential_necessity L S hDiff hM hRows
      (entrySequenceMeasure L.toCenteredUnitLaw) (sampledProfileSequence S)
      (sampledProfileSequence_measurable S) (sampledProfileSequence_map L.toCenteredUnitLaw S)
      id tendsto_id ν hLimit
  · rintro ⟨hRot, hBound, hRatio⟩
    exact ⟨boundedRealizingProfileSequence ν hM hBound hRatio,
      boundedRealizingProfileSequence_vanishing ν hM hBound hRatio,
      fun n => (boundedRealizingProfile_bounds ν hM hBound hRatio n).2.2.1,
      fun n => (boundedRealizingProfile_bounds ν hM hBound hRatio n).2.2.2,
      theorem53_canonical_ESD_realization L ν hM hRot hBound hRatio⟩

end EllipticLaw.Section5
