module

public import EllipticLaw.Section4.ReferenceFourthProfile
public import EllipticLaw.Section4.WeightedPairCycleBound

/-! # The cycle estimate for the actual normalized Section 4 reference profile

This is a statement about the weighted permutation pair. The fourth-moment
expansion identifying it with a polynomial moment is a separate result.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem reference_cycle_normalized_bound (S : Profile ι) (q : ι → ℝ) {M k ε : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hN : 0 < Fintype.card ι) (hq : ∀ i, 0 < q i)
    (hM : 0 < M) (hk : 1 ≤ k) (hrow : ∀ i, ∑ j, S i j ≤ M) (hcol : ∀ j, ∑ i, S i j ≤ M)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hentry : ∀ i j, S i j ≤ M * ε)
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    let T := referenceSecondProfile S q M
    let κ := referenceFourthProfile S q k
    let hT := referenceSecondProfile_nonneg S q hS (fun i => (hq i).le) hM
    let hZ := referenceSecondProfile_permanent_pos S q hS hq hM
    0 ≤ Real.log (pairCycleExpectation T hT hZ κ) / Fintype.card ι ∧
      Real.log (pairCycleExpectation T hT hZ κ) / Fintype.card ι ≤
      Real.log 3 / (L : ℝ) + ((2 * ∑ i, Real.log (1 + M / q i)) / Fintype.card ι) / m +
        (max 3 k) ^ m * (2 * k - 1 + 2 * 2 ^ L) * ε / m := by
  intro T κ hT hZ
  have hh := weighted_pair_cycle_normalized_bound T κ hT hN hZ
    (referenceSecondProfile_row_sum S q (fun i => (hq i).le) hM hrow)
    (referenceSecondProfile_column_sum S q hS (fun i => (hq i).le) hM hcol)
    (referenceFourthProfile_one_le S q hS hq hk) (le_max_left 3 k)
    (referenceFourthProfile_upper S q hS hq (le_max_left 3 k) (le_max_right 3 k)) hε
    (referenceSecondProfile_off_diagonal S q hS (fun i => (hq i).le) hM hentry)
    (reference_shared_edge_sum_bound S q hS hq hM hk hrow hε hε1 hentry) hL hm
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hp := referenceSecondProfile_log_permanent_lower S q hS hq hM
  have hPressure := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)
  have hPN := div_le_div_of_nonneg_right hPressure (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)
  have hPm := div_le_div_of_nonneg_right hPN (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have he : (2 * -Real.log (Matrix.permanent T) / (Fintype.card ι : ℝ)) / (m : ℝ) =
      (-2 * Real.log (Matrix.permanent T) / Fintype.card ι) / m := by ring
  rw [he] at hPm
  exact add_le_add (add_le_add (le_refl _) hPm) (le_refl _)

end EllipticLaw.Section4
