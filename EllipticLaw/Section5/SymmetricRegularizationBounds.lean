module

public import EllipticLaw.Section5.SymmetricDysonBounds
public import EllipticLaw.Section4.FockZeroHeightPotential

/-! # Removing regularization for a symmetric profile, uniformly in its variances -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def symmetricHeightDerivativeBound (a : ι → ℂ) (z : ℂ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, 1 / (2 * ‖z - a i‖)

theorem symmetricHeightDerivativeBound_nonneg (a : ι → ℂ) (z : ℂ) :
    0 ≤ symmetricHeightDerivativeBound a z := by
  unfold symmetricHeightDerivativeBound
  positivity

theorem symmetric_regularized_potential_increment (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (z : ℂ) (hz : ∀ i, z ≠ a i)
    {ε η : ℝ} (hε : 0 < ε) (hεη : ε ≤ η) :
    |fockRegularizedLogPotential S a η z - fockRegularizedLogPotential S a ε z| ≤
      symmetricHeightDerivativeBound a z * (η - ε) := by
  let F := fun t : ℝ => fockRegularizedLogPotential S a t z
  let d := fun t : ℝ => if ht : 0 < t then (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, (canonicalPositiveDysonSolution S (fun j => Complex.normSq (a j - z)) hS
        (fun j => Complex.normSq_nonneg _) ht).u i else 0
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F (d t) t := by
    have hh := fockRegularizedLogPotential_hasDerivAt_dyson S hS a z ht
    simpa only [F, d, dif_pos ht, normSq_deformation_eq_diagonalActivity] using hh
  have hBound (t : ℝ) (ht : 0 < t) : ‖d t‖ ≤ symmetricHeightDerivativeBound a z := by
    let D := canonicalPositiveDysonSolution S (fun j => Complex.normSq (a j - z)) hS
      (fun j => Complex.normSq_nonneg _) ht
    have hu (i : ι) : D.u i ≤ 1 / (2 * ‖z - a i‖) := by
      apply (symmetric_dyson_pointwise_bound D hS (fun j => Complex.normSq_nonneg _) ht hSym i
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i))) ?_).1
      rw [Complex.normSq_eq_norm_sq, norm_sub_rev]
    have hnn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, D.u i := by
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun i _ => (D.u_pos i).le))
    rw [show d t = (Fintype.card ι : ℝ)⁻¹ * ∑ i, D.u i from dif_pos ht,
      Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hu i)) (by positivity)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (ht : t ∈ Set.Icc ε η) => (hd t (hε.trans_le ht.1)).hasDerivWithinAt)
    (fun t (ht : t ∈ Set.Icc ε η) => hBound t (hε.trans_le ht.1))
    (convex_Icc ε η) (show ε ∈ Set.Icc ε η from ⟨le_rfl, hεη⟩)
    (show η ∈ Set.Icc ε η from ⟨hεη, le_rfl⟩)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hεη)] using hh

theorem symmetric_regularization_error_bound (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (z : ℂ) (hz : ∀ i, z ≠ a i) {η : ℝ} (hη : 0 < η) :
    |fockRegularizedLogPotential S a η z - fockZeroHeightLogPotentialRepresentative S a z| ≤
      η * symmetricHeightDerivativeBound a z := by
  let ε : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hZero : Tendsto ε atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hF := fockRegularizedLogPotential_tendsto_zeroHeight S hS a z (fun i => (hz i).symm) ε hε hZero
  have hAbs := ((tendsto_const_nhds (x := fockRegularizedLogPotential S a η z)).sub hF).abs
  apply le_of_tendsto hAbs
  filter_upwards [hZero.eventually (gt_mem_nhds hη)] with n hn
  have hb := symmetric_regularized_potential_increment S hS hSym a z hz (hε n) hn.le
  have hC := symmetricHeightDerivativeBound_nonneg a z
  have hm := mul_le_mul_of_nonneg_left (show η - ε n ≤ η by linarith [hε n]) hC
  exact hb.trans (by simpa only [mul_comm] using hm)

end EllipticLaw.Section5
