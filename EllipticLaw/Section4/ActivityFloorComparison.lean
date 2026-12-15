module

public import EllipticLaw.Section4.DysonProfilePotential
public import EllipticLaw.Section4.ZeroHeightPermanentUpper
public import EllipticLaw.Section4.ActivityComparison

/-! # Raising small activities in the finite permanent/Dyson comparison -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem zeroHeight_floor_gap_comparison (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (t : ℝ) :
    Real.log (Matrix.permanent (activityMatrix S q)) - zeroHeightDysonPotential S q hS hq ≤
      Real.log (Matrix.permanent (activityMatrix S (fun i => max (q i) t))) -
        zeroHeightDysonPotential S (fun i => max (q i) t) hS (fun i => (hq i).trans_le (le_max_left _ _)) +
        ∑ i, Real.log (max (q i) t / q i) := by
  have hp := (log_activity_permanent_raise_floor S q hS hq t).1
  have hd := (zeroHeightDysonPotential_activity_ratio_bounds S q (fun i => max (q i) t) hS hq
    (fun i => le_max_left _ _)).2
  linarith

theorem permanent_dyson_pointwise_floor_bound [Nonempty ι] (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (z : ℂ)
    (hz : ∀ i, 0 < diagonalActivity a z i)
    (hfloor : (Real.log (Matrix.permanent (activityMatrix S (fun i => max (diagonalActivity a z i) t))) -
      zeroHeightDysonPotential S (fun i => max (diagonalActivity a z i) t) hS
        (fun i => ht.trans_le (le_max_right _ _))) / (Fintype.card ι : ℝ) ≤ ε) :
    max 0 (permanentPressure S a z - dysonProfilePotential S a hS z) ≤ ε / 2 + activityFloorAverage a t z := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcomp := zeroHeight_floor_gap_comparison S (diagonalActivity a z) hS hz t
  have hcost : (∑ i, Real.log (max (diagonalActivity a z i) t / diagonalActivity a z i)) =
      ∑ i, activityFloorKernel t (a i) z := by
    apply Finset.sum_congr rfl
    intro i _
    rw [log_max_activity_ratio (hz i) ht]
    rfl
  rw [hcost] at hcomp
  have hfl := (div_le_iff₀ hN).mp hfloor
  rw [dysonProfilePotential_off_centers S a hS z hz]
  apply max_le
  · exact add_nonneg (div_nonneg hε (by norm_num)) (activityFloorAverage_nonneg a t z)
  · change Real.log (Matrix.permanent (activityMatrix S (diagonalActivity a z))) / (2 * Fintype.card ι) -
      zeroHeightDysonPotential S (diagonalActivity a z) hS hz / (2 * Fintype.card ι) ≤
        ε / 2 + (∑ i, activityFloorKernel t (a i) z) / (2 * Fintype.card ι)
    rw [← sub_div]
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hN)).mpr
    have he : (ε / 2 + (∑ i, activityFloorKernel t (a i) z) / (2 * Fintype.card ι)) * (2 * Fintype.card ι) =
        ε * Fintype.card ι + ∑ i, activityFloorKernel t (a i) z := by
      field_simp [hN.ne']
      <;> ring
    rw [he]
    linarith

theorem uniform_permanent_dyson_pointwise_upper (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (a : Fin (n + 1) → ℂ), ∀ᵐ z ∂(volume : Measure ℂ),
      max 0 (permanentPressure (S.S n) a z - dysonProfilePotential (S.S n) a (S.nonneg n) z) ≤
        ε / 2 + activityFloorAverage a t z := by
  filter_upwards [uniform_log_permanent_zeroHeight_upper S hS hlog ht hε] with n hn
  intro a
  filter_upwards [ae_diagonalActivity_pos a] with z hz
  apply permanent_dyson_pointwise_floor_bound (S.S n) a (S.nonneg n) ht hε.le z hz
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    hn (fun i => max (diagonalActivity a z i) t) (fun i => le_max_right _ _)

end EllipticLaw.Section4
