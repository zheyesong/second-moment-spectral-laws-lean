module

public import EllipticLaw.Appendix.MatchingRootPotentialConvergence
public import EllipticLaw.Section3

/-! # The full matching term gives an unconditional pressure lower bound

The target is the actual semicircle logarithmic potential. Identification with
the ellipse potential on the exterior is a separate result.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem matchingPartition_normalized_log_lower {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (τ z : ℂ)
    (hz : matchingValue S τ Finset.univ z ≠ 0) :
    2 * (Real.log ‖matchingValue S τ Finset.univ z‖ / Fintype.card ι) ≤
      Real.log (matchingPartition S τ z) / Fintype.card ι := by
  have hn : 0 < ‖matchingValue S τ Finset.univ z‖ := norm_pos_iff.mpr hz
  have hpart := matching_full_term_le_partition hS τ z
  change ‖matchingValue S τ Finset.univ z‖ ^ 2 ≤ matchingPartition S τ z at hpart
  have hh := Real.log_le_log (sq_pos_of_pos hn) hpart
  rw [Real.log_pow] at hh
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hdiv := div_le_div_of_nonneg_right hh hd
  convert hdiv using 1
  ring

theorem matchingPartition_full_pressure_lower (S : ProfileSequence) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z : ℂ) (hz : z ∉ focalSegment ρ) :
    AsymptoticLower (fun n => Real.log (matchingPartition (S.S n) (ρ : ℂ) z) / (n + 1 : ℝ))
      (2 * semicirclePotential ρ z) := by
  have hh := (matching_full_logPotential_tendsto S hρ hρ1 z hz).const_mul 2
  intro ε hε
  have hev := (tendsto_order.mp hh).1 (2 * semicirclePotential ρ z - ε) (by linarith)
  filter_upwards [hev] with n hn
  exact le_trans hn.le (by
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using!
      matchingPartition_normalized_log_lower (S.S n) (S.stochastic n).nonneg (ρ : ℂ) z
        (matchingValue_ne_zero_off_focalSegment (S.S n) (S.stochastic n).nonneg
          (S.stochastic n).symmetric (fun i => ((S.stochastic n).row_sum i).le) ρ hρ hz _))

end EllipticLaw
