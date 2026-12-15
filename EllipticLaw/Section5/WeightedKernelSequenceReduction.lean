module

public import EllipticLaw.Section5.PlaneWeightOscillationError
public import EllipticLaw.Section5.ProfileWordCStarEmbedding

/-! # Vanishing mean oscillation reduces weighted tree coefficients to a diagonal profile -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def envelopeWeightedSequence (K : GeneralProfileSequence)
    (b : (n : ℕ) → Fin (n + 1) → ℝ) (hb : ∀ n i, 0 ≤ b n i) : GeneralProfileSequence where
  S n := weightedKernelProfile (K.S n) (b n)
  nonneg n := weightedKernelProfile_nonneg (K.S n) (K.nonneg n) (b n) (hb n)

def diagonalEnvelopeSequence (b : (n : ℕ) → Fin (n + 1) → ℝ) : GeneralProfileSequence where
  S n := Matrix.diagonal (fun i => b n i ^ 2)
  nonneg n i j := by
    by_cases hij : i = j
    · subst j; simp only [Matrix.diagonal_apply_eq]; positivity
    · simp only [Matrix.diagonal_apply_ne _ hij, le_refl]

theorem weighted_tree_coefficients_reduce_to_diagonal (K : GeneralProfileSequence)
    (hSym : ∀ n i j, K.S n i j = K.S n j i)
    (hRows : ∀ᶠ n in atTop, ∀ i, (∑ j, K.S n i j) = 1)
    (b : (n : ℕ) → Fin (n + 1) → ℝ) (hb : ∀ n i, 0 ≤ b n i)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ n i, b n i ≤ B)
    (hOsc : Tendsto (fun n => averageKernelOscillation (K.S n) (b n)) atTop (nhds 0))
    (t : MarkedPlaneTree) :
    Tendsto (fun n => markedPlaneWeight t ((envelopeWeightedSequence K b hb).S n) (fun _ => 0) -
      markedPlaneWeight t ((diagonalEnvelopeSequence b).S n) (fun _ => 0)) atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hBound : ∀ᶠ n in atTop,
      ‖markedPlaneWeight t ((envelopeWeightedSequence K b hb).S n) (fun _ => 0) -
        markedPlaneWeight t ((diagonalEnvelopeSequence b).S n) (fun _ => 0)‖ ≤
        planeTreeOscillationConstant B t * averageKernelOscillation (K.S n) (b n) := by
    filter_upwards [hRows] with n hn
    exact weighted_plane_weight_diagonal_error (K.S n) (K.nonneg n) (hSym n) hn
      (b n) hB (hb n) (hbB n) t
  have hLim := hOsc.const_mul (planeTreeOscillationConstant B t)
  rw [mul_zero] at hLim
  exact squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) hBound hLim

end EllipticLaw.Section5
