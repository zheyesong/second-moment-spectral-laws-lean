module

public import EllipticLaw.Section5.WeightedPeriodicBandExample
public import EllipticLaw.Section5.CanonicalRadialRealization

/-! # A literal countable-product random matrix process for the weighted-band example -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem weighted_periodic_band_canonical_ESD (L : EntryLaw) (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B) (hRiemann : UniformDarbouxIntegrable b)
    (W : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0)) :
    let S := weightedPeriodicBandSequence b hb W
    TendstoInMeasure (entrySequenceMeasure L.toCenteredUnitLaw)
      (fun n x => boundedLipschitzDist (empiricalEigenvalueMeasure (sampledProfileSequence S n x))
        (envelopeCircularMixture b : Measure ℂ)) atTop (fun _ => 0) := by
  exact weighted_periodic_band_ESD_inProbability b hb hB hbB hRiemann W hSub L hW
    (entrySequenceMeasure L.toCenteredUnitLaw) _ (sampledProfileSequence_measurable _)
    (sampledProfileSequence_map L.toCenteredUnitLaw _)

end EllipticLaw.Section5
