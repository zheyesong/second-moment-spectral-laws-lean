module

public import EllipticLaw.Section5.RiemannEnvelopeCriterion
public import EllipticLaw.Section5.WeightedBandESDLimit
public import EllipticLaw.Section5.WeightedBandGraphTreeLimits

/-! # The paper's weighted periodic-band example with Darboux-integrable envelopes

Riemann integrability is the vanishing difference of the upper and lower Darboux
sums on uniform partitions. The Lebesgue criterion is proved in both directions
in `RiemannEnvelopeCriterion`; no continuity assumption is added here.
The results hold on the sampled unit interval without needing periodicity, hence
in particular for the paper's period-one envelopes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x) {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B)
  (hRiemann : UniformDarbouxIntegrable b) (W : ℕ → ℕ)
  (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))

include hb hB hbB hRiemann hSub

theorem weighted_periodic_band_brown_limit :
    Tendsto (fun n => fockBrownMeasure (weightedPeriodicBandProfile b n (W n))
      (weightedPeriodicBandProfile_nonneg b hb n (W n)) (fun _ => 0)) atTop
      (nhds (envelopeCircularMixture b)) :=
  weighted_band_brown_weak_limit b hb hB hbB
    (uniformDarbouxIntegrable_ae_continuous b hb hbB hRiemann) W hSub

theorem weighted_periodic_band_tree_limit {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) :
    Tendsto (fun n => treeWeight T (weightedPeriodicBandProfile b n (W n))
      (weightedPeriodicBandProfile_symmetric b n (W n))) atTop
      (nhds (∫ x in Ico (0 : ℝ) 1, b x ^ (2 * Nat.card T.edgeSet))) :=
  weighted_band_graph_tree_power_integral T hT b hb hB hbB
    (uniformDarbouxIntegrable_ae_continuous b hb hbB hRiemann) W hSub

variable (L : EntryLaw) (hW : Tendsto W atTop atTop)
  {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
  (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  (hX : ∀ n, Measurable (X n))
  (hlaw : ∀ n, Measure.map (X n) m = Measure.map (randomMatrix (weightedPeriodicBandProfile b n (W n)))
    (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))

include hW hX hlaw

theorem weighted_periodic_band_ESD_inProbability :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω))
      (envelopeCircularMixture b : Measure ℂ)) atTop (fun _ => 0) :=
  weighted_band_ESD_inProbability L b hb hB hbB
    (uniformDarbouxIntegrable_ae_continuous b hb hbB hRiemann) W hW hSub m X hX hlaw

theorem weighted_periodic_band_ESD_mean :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω))
      (envelopeCircularMixture b : Measure ℂ) ∂m) atTop (nhds 0) :=
  weighted_band_ESD_mean L b hb hB hbB
    (uniformDarbouxIntegrable_ae_continuous b hb hbB hRiemann) W hW hSub m X hX hlaw

theorem weighted_periodic_band_ESD_almostSure {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) C β) :
    ∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop
      (nhds (envelopeCircularMixture b)) :=
  weighted_band_ESD_almostSure L b hb hB hbB
    (uniformDarbouxIntegrable_ae_continuous b hb hbB hRiemann) W hW hSub m X hX hlaw hC hβ hEntry

end EllipticLaw.Section5
