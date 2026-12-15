module

public import EllipticLaw.Section5.SymmetricFixedHeightLogConvergence
public import EllipticLaw.Section5.RegularizedLogUniformBounds
public import EllipticLaw.Section5.BoundedPointwiseLocalL1

/-! # Fixed-height marked-tree limits exist in local L1 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem symmetric_fixedHeight_local_limit (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    (hSym : ∀ n i j, S.S n i j = S.S n j i) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M) (hCols : ∀ n j, (∑ i, S.S n i j) ≤ M)
    (ha : ∀ n i, ‖a n i‖ ≤ A) {η : ℝ} (hη : 0 < η) :
    ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1
      (fun n => fockRegularizedLogPotential (S.S n) (a n) η) g := by
  choose g hg using (fun z => symmetric_fixedHeight_log_converges S a hMarked hSym
    hM hA hRows hCols ha hη z)
  refine ⟨g, bounded_pointwise_limit_local_L1 _ g ?_ hg ?_⟩
  · intro n
    exact (fockRegularizedLogPotential_continuous (S.S n) (S.nonneg n) (a n) hη).measurable
  · intro R
    refine ⟨(|Real.log (η ^ 2)| +
      |Real.log ((A + 2 * Real.sqrt M + max R 0) ^ 2 + η ^ 2)|) / 2, ?_⟩
    intro n z hz
    exact fockRegularizedLogPotential_uniform_disk_bound (S.S n) (S.nonneg n) hM hA
      (hRows n) (hCols n) (a n) (ha n) hη R hz

end EllipticLaw.Section5
