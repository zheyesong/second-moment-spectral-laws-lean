module

public import EllipticLaw.PeriodicBandProfiles
public import EllipticLaw.CanonicalMatrixSequence
public import Mathlib.Data.Nat.Log

/-! # Elliptic laws for periodic bands, including iterated logarithmic bandwidth

Every fixed iterate of the natural binary logarithm still tends to infinity.
Clipping only ensures a positive bandwidth not exceeding the matrix size.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem periodicBand_almostSure_ellipticLaw (P : PairLaw) (D : DiagonalLaw)
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) :
    Obligations.AlmostSureEllipticLaw P D (arbitraryPeriodicBandProfileSequence r hr) :=
  almostSureEllipticLaw_proved P D (arbitraryPeriodicBandProfileSequence r hr)

theorem periodicBand_mean_boundedLipschitz_ellipticLaw (P : PairLaw) (D : DiagonalLaw)
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ∫ ω,
      boundedLipschitzDist (empiricalEigenvalueMeasure (reciprocalMatrix P D
        ((arbitraryPeriodicBandProfileSequence r hr).S n) ω)) (ellipticMeasure P.tau)
          ∂sampleMeasure P D (n+1)) atTop (nhds 0) :=
  canonical_mean_boundedLipschitz_ellipticLaw_proved P D (arbitraryPeriodicBandProfileSequence r hr)

theorem nat_log2_tendsto_atTop : Tendsto Nat.log2 atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  have hn0 : n≠0 := by
    have hp : 0 < 2^b := by positivity
    omega
  exact (Nat.le_log2 hn0).mpr hn

theorem iteratedLogBandwidth_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ => (Nat.log2^[k]) (n+1)) atTop atTop := by
  have hN : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  exact (nat_log2_tendsto_atTop.iterate k).comp hN

def iteratedLogBandProfileSequence (k : ℕ) : ProfileSequence :=
  arbitraryPeriodicBandProfileSequence (fun n => (Nat.log2^[k]) (n+1)) (iteratedLogBandwidth_tendsto k)

theorem iteratedLogBand_almostSure_ellipticLaw (P : PairLaw) (D : DiagonalLaw) (k : ℕ) :
    Obligations.AlmostSureEllipticLaw P D (iteratedLogBandProfileSequence k) :=
  almostSureEllipticLaw_proved P D (iteratedLogBandProfileSequence k)

theorem iteratedLogBand_mean_boundedLipschitz_ellipticLaw (P : PairLaw) (D : DiagonalLaw) (k : ℕ) :
    Tendsto (fun n => ∫ ω,
      boundedLipschitzDist (empiricalEigenvalueMeasure
        (reciprocalMatrix P D ((iteratedLogBandProfileSequence k).S n) ω)) (ellipticMeasure P.tau)
          ∂sampleMeasure P D (n+1)) atTop (nhds 0) :=
  canonical_mean_boundedLipschitz_ellipticLaw_proved P D (iteratedLogBandProfileSequence k)

theorem sqrtBand_almostSure_ellipticLaw (P : PairLaw) (D : DiagonalLaw) :
    Obligations.AlmostSureEllipticLaw P D sqrtBandProfileSequence :=
  almostSureEllipticLaw_proved P D sqrtBandProfileSequence

theorem sqrtBand_mean_boundedLipschitz_ellipticLaw (P : PairLaw) (D : DiagonalLaw) :
    Tendsto (fun n => ∫ ω,
      boundedLipschitzDist (empiricalEigenvalueMeasure
        (reciprocalMatrix P D (sqrtBandProfileSequence.S n) ω)) (ellipticMeasure P.tau)
          ∂sampleMeasure P D (n+1)) atTop (nhds 0) :=
  canonical_mean_boundedLipschitz_ellipticLaw_proved P D sqrtBandProfileSequence

end EllipticLaw
