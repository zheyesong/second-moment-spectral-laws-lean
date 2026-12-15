module

public import EllipticLaw.Section5.AlmostEverywhereBandOscillation
public import EllipticLaw.Section5.TreeBrownPotentialTransfer

/-! # Weighted periodic bands and their diagonal circular mixtures have the same limiting potential -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem ae_continuous_band_tree_reduction (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B)
    (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x)
    (W : ℕ → ℕ) (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))
    (t : MarkedPlaneTree) :
    Tendsto (fun n => markedPlaneWeight t (weightedPeriodicBandProfile b n (W n)) (fun _ => 0) -
      markedPlaneWeight t ((diagonalEnvelopeSequence (sampledEnvelope b)).S n) (fun _ => 0))
      atTop (nhds 0) := by
  exact weighted_tree_coefficients_reduce_to_diagonal (rawPeriodicBandSequence W)
    (fun n => periodicBandKernel_symmetric n (W n))
    (periodicBandKernel_eventually_stochastic W hSub) (sampledEnvelope b)
    (fun n i => hb _) hB (fun n i => hbB _)
    (ae_continuous_band_average_oscillation b W (fun x _ => by rw [abs_of_nonneg (hb x)]; exact hbB x)
      hCont hSub) t

theorem diagonalEnvelopeSequence_symmetric (b : (n : ℕ) → Fin (n + 1) → ℝ) :
    ∀ n i j, (diagonalEnvelopeSequence b).S n i j = (diagonalEnvelopeSequence b).S n j i := by
  intro n i j
  by_cases hij : i = j
  · subst j; rfl
  · simp [diagonalEnvelopeSequence, Matrix.diagonal_apply, hij, Ne.symm hij]

theorem diagonalEnvelopeSequence_row_bound (b : (n : ℕ) → Fin (n + 1) → ℝ)
    (hb : ∀ n i, 0 ≤ b n i) {B : ℝ} (hbB : ∀ n i, b n i ≤ B) :
    ∀ n i, (∑ j, (diagonalEnvelopeSequence b).S n i j) ≤ B ^ 2 := by
  intro n i
  simp only [diagonalEnvelopeSequence, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact pow_le_pow_left₀ (hb n i) (hbB n i) 2

theorem band_diagonal_brown_potential_difference (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B)
    (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x)
    (W : ℕ → ℕ) (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))
    (R : ℝ) :
    Tendsto (fun n => planarLocalDistance
      (measureLogPotential (fockBrownMeasure (weightedPeriodicBandProfile b n (W n))
        (weightedPeriodicBandProfile_nonneg b hb n (W n)) (fun _ => 0)))
      (measureLogPotential (fockBrownMeasure ((diagonalEnvelopeSequence (sampledEnvelope b)).S n)
        ((diagonalEnvelopeSequence (sampledEnvelope b)).nonneg n) (fun _ => 0))) R)
      atTop (nhds 0) := by
  let S := weightedPeriodicBandSequence b hb W
  let T := diagonalEnvelopeSequence (sampledEnvelope b)
  have hSymS : ∀ n i j, S.S n i j = S.S n j i := fun n => weightedPeriodicBandProfile_symmetric b n (W n)
  have hSymT := diagonalEnvelopeSequence_symmetric (sampledEnvelope b)
  have hRowsT := diagonalEnvelopeSequence_row_bound (sampledEnvelope b) (fun n i => hb _) (fun n i => hbB _)
  have hColsT : ∀ n j, (∑ i, T.S n i j) ≤ B ^ 2 := by
    intro n j
    simpa only [T, hSymT n] using hRowsT n j
  exact tree_brown_potential_difference_tendsto S T hSymS hSymT (sq_nonneg B) (le_refl (0 : ℝ))
    (weightedPeriodicBandSequence_row_bound b hb hB hbB W)
    (weightedPeriodicBandSequence_column_bound b hb hB hbB W) hRowsT hColsT
    (fun _ _ => 0) (fun _ _ => by simp)
    (ae_continuous_band_tree_reduction b hb hB hbB hCont W hSub) R

end EllipticLaw.Section5
